use formal_lec_harness::check::{self, CheckError, Limits};
use formal_lec_harness::corpus;
use formal_lec_harness::design::{Design, Direction, Expectation, Pair, Port};
use formal_lec_harness::logic::{self, SignalMap};
use formal_lec_harness::verdict::{Bound, Verdict};

fn map(entries: &[(&str, &str)]) -> SignalMap {
    logic::signals(entries).expect("literal signal map")
}

#[test]
fn six_pairs_classify_as_expected_without_an_oracle() {
    let limits = Limits::default();
    assert_eq!(corpus::ALL.len(), 6);
    for pair in corpus::ALL.iter() {
        pair.check_interface().expect("matching port widths");
        let verdict = check::classify(pair, &limits).expect("classification");
        match (pair.expected, &verdict) {
            (Expectation::Equivalent, Verdict::Equivalent) => {}
            (Expectation::NonEquivalent, Verdict::NonEquivalent { .. }) => {}
            other => panic!("{} classified as {:?}", pair.name, other.1),
        }
    }
}

#[test]
fn corpus_covers_three_equivalent_and_three_non_equivalent_pairs() {
    let equivalent = corpus::ALL
        .iter()
        .filter(|pair| pair.expected == Expectation::Equivalent)
        .map(|pair| pair.name)
        .collect::<Vec<_>>();
    let non_equivalent = corpus::ALL
        .iter()
        .filter(|pair| pair.expected == Expectation::NonEquivalent)
        .map(|pair| pair.name)
        .collect::<Vec<_>>();
    assert_eq!(equivalent, ["adder8", "demorgan", "mux4"]);
    assert_eq!(
        non_equivalent,
        ["carry_polarity", "shift_tap", "corner_minterm"]
    );
}

#[test]
fn counterexamples_are_the_first_differing_assignment() {
    let carry = map(&[("a", "1'b0"), ("b", "1'b0"), ("cin", "1'b0")]);
    let shift = map(&[("data", "8'b00000001"), ("sel", "3'b000")]);
    let corner = map(&[("a", "2'b11"), ("b", "2'b11")]);
    let expected = [
        ("carry_polarity", carry, vec!["cout"]),
        ("shift_tap", shift, vec!["out"]),
        ("corner_minterm", corner, vec!["eq"]),
    ];
    for (name, inputs, differing) in expected {
        let pair = corpus::get(name).expect("fixture");
        let Verdict::NonEquivalent { counterexample } =
            check::classify(pair, &Limits::default()).expect("classification")
        else {
            panic!("{name} should be non-equivalent");
        };
        assert_eq!(counterexample.inputs, inputs, "{name}");
        assert_eq!(counterexample.differing_outputs, differing, "{name}");
    }
}

#[test]
fn every_counterexample_replays_to_a_differing_output() {
    for pair in corpus::ALL.iter() {
        let Verdict::NonEquivalent { counterexample } =
            check::classify(pair, &Limits::default()).expect("classification")
        else {
            continue;
        };
        let replayed = check::replay(pair, &counterexample.inputs).expect("replay");
        assert_eq!(replayed, counterexample, "{}", pair.name);
        assert!(!replayed.differing_outputs.is_empty(), "{}", pair.name);
    }
}

#[test]
fn exhaustive_classification_is_bounded() {
    let corner = corpus::get("corner_minterm").expect("fixture");
    let sample_only =
        check::classify(corner, &Limits { max_assignments: 8 }).expect("classification");
    assert_eq!(
        sample_only,
        Verdict::Unknown {
            bound: Bound::Inputs { assignments: 8 },
            reason: "16 primary-input assignments exceed the exhaustive bound of 8 assignments; \
                     matching samples are not an equivalence proof"
                .to_string(),
        }
    );
    let complete = check::classify(
        corner,
        &Limits {
            max_assignments: 16,
        },
    )
    .expect("classification");
    assert!(matches!(complete, Verdict::NonEquivalent { .. }));

    let demorgan = corpus::get("demorgan").expect("fixture");
    let bounded = check::classify(
        demorgan,
        &Limits {
            max_assignments: 15,
        },
    )
    .expect("classification");
    assert!(matches!(
        bounded,
        Verdict::Unknown {
            bound: Bound::Inputs { assignments: 15 },
            ..
        }
    ));
    let exhaustive = check::classify(demorgan, &Limits::default()).expect("classification");
    assert_eq!(exhaustive, Verdict::Equivalent);
}

#[test]
fn an_input_space_beyond_u64_is_sampled_without_overflow() {
    static WIDE_PORTS: &[Port] = &[
        Port {
            name: "lo",
            direction: Direction::Input,
            width: 64,
        },
        Port {
            name: "hi",
            direction: Direction::Input,
            width: 8,
        },
        Port {
            name: "y",
            direction: Direction::Output,
            width: 1,
        },
    ];
    fn xor_low_bits(inputs: &SignalMap) -> SignalMap {
        [(
            "y".to_string(),
            logic::Signal::new(vec![inputs["lo"].bit(0).xor(inputs["hi"].bit(0))]),
        )]
        .into_iter()
        .collect()
    }
    let design = Design {
        module: "wide",
        path: "none",
        source: "",
        ports: WIDE_PORTS,
        evaluate: xor_low_bits,
    };
    let pair = Pair {
        name: "wide",
        summary: "",
        gold: design,
        gate: design,
        expected: Expectation::Equivalent,
        four_state: &[],
    };
    assert_eq!(check::input_bits(&pair), 72);
    assert_eq!(check::input_space(&pair), None);
    assert_eq!(
        check::classify(&pair, &Limits { max_assignments: 4 }).expect("classification"),
        Verdict::Unknown {
            bound: Bound::Inputs { assignments: 4 },
            reason: "72 primary-input bits, an input space of at least 2^64 assignments, exceed the \
                     exhaustive bound of 4 assignments; matching samples are not an equivalence proof"
                .to_string(),
        }
    );
}

#[test]
fn witnesses_are_validated_before_replay() {
    let carry = corpus::get("carry_polarity").expect("fixture");
    let differing = check::replay(
        carry,
        &map(&[("a", "1'b0"), ("b", "1'b0"), ("cin", "1'b0")]),
    )
    .expect("replay");
    assert_eq!(differing.differing_outputs, ["cout"]);
    assert_eq!(differing.gold_outputs["cout"], "1'b0".parse().unwrap());
    assert_eq!(differing.gate_outputs["cout"], "1'b1".parse().unwrap());

    let incomplete = check::replay(carry, &map(&[("a", "1'b0"), ("cin", "1'b0")]));
    assert_eq!(
        incomplete,
        Err(CheckError::WitnessIncomplete {
            missing: vec!["b".to_string()]
        })
    );

    let unknown_signal = check::replay(
        carry,
        &map(&[
            ("a", "1'b0"),
            ("b", "1'b0"),
            ("cin", "1'b0"),
            ("clk", "1'b0"),
        ]),
    );
    assert_eq!(
        unknown_signal,
        Err(CheckError::WitnessUnknownSignal {
            name: "clk".to_string()
        })
    );

    let not_concrete = check::replay(
        carry,
        &map(&[("a", "1'bx"), ("b", "1'b0"), ("cin", "1'b0")]),
    );
    assert_eq!(
        not_concrete,
        Err(CheckError::WitnessNotConcrete {
            name: "a".to_string()
        })
    );

    let wrong_width = check::replay(
        carry,
        &map(&[("a", "2'b00"), ("b", "1'b0"), ("cin", "1'b0")]),
    );
    assert_eq!(
        wrong_width,
        Err(CheckError::WitnessWidth {
            name: "a".to_string(),
            expected: 1,
            found: 2
        })
    );

    let mux = corpus::get("mux4").expect("fixture");
    let no_difference = check::replay(mux, &map(&[("d", "4'b0000"), ("sel", "2'b00")]));
    assert_eq!(no_difference, Err(CheckError::WitnessNoDifference));
}

#[test]
fn a_counterexample_read_from_json_is_judged_by_its_inputs() {
    let carry = corpus::get("carry_polarity").expect("fixture");
    let honest = r#"{"verdict":"non_equivalent","counterexample":{"inputs":{"a":"1'b1","b":"1'b0","cin":"1'b1"},"gold_outputs":{"cout":"1'b1","sum":"1'b0"},"gate_outputs":{"cout":"1'b0","sum":"1'b0"},"differing_outputs":["cout"]}}"#;
    let Verdict::NonEquivalent { counterexample } =
        serde_json::from_str::<Verdict>(honest).expect("verdict")
    else {
        panic!("the document names a non-equivalent verdict");
    };
    assert_eq!(
        check::replay(carry, &counterexample.inputs),
        Ok(counterexample)
    );

    let lying = r#"{"verdict":"non_equivalent","counterexample":{"inputs":{"a":"1'b1","b":"1'b0","cin":"1'b0"},"gold_outputs":{"cout":"1'b1","sum":"1'b0"},"gate_outputs":{"cout":"1'b1","sum":"1'b0"},"differing_outputs":["sum"]}}"#;
    let Verdict::NonEquivalent { counterexample } =
        serde_json::from_str::<Verdict>(lying).expect("verdict")
    else {
        panic!("the document names a non-equivalent verdict");
    };
    let replayed = check::replay(carry, &counterexample.inputs).expect("the inputs do differ");
    assert_eq!(replayed.differing_outputs, ["cout"]);
    assert_eq!(replayed.inputs, counterexample.inputs);
    assert_ne!(replayed, counterexample);

    let undefined = r#"{"verdict":"non_equivalent","counterexample":{"inputs":{"a":"1'bx","b":"1'b0","cin":"1'b1"},"gold_outputs":{"cout":"1'b1","sum":"1'b0"},"gate_outputs":{"cout":"1'b0","sum":"1'b0"},"differing_outputs":["cout"]}}"#;
    let Verdict::NonEquivalent { counterexample } =
        serde_json::from_str::<Verdict>(undefined).expect("verdict")
    else {
        panic!("the document names a non-equivalent verdict");
    };
    assert_eq!(
        check::replay(carry, &counterexample.inputs),
        Err(CheckError::WitnessNotConcrete {
            name: "a".to_string()
        })
    );
}

#[test]
fn four_state_vectors_hold_for_each_design() {
    for pair in corpus::ALL.iter() {
        assert_eq!(
            check::check_four_state(pair),
            Ok(pair.four_state.len()),
            "{}",
            pair.name
        );
    }
}

#[test]
fn four_state_checks_reject_a_wrong_expectation() {
    let pair = corpus::get("mux4").expect("fixture");
    let vector = pair
        .four_state
        .iter()
        .find(|vector| vector.name == "conflicting_data_under_unknown_select")
        .expect("vector");
    assert_ne!(vector.gold, vector.gate);
    let tampered: &'static [formal_lec_harness::design::FourStateVector] = Box::leak(
        vec![formal_lec_harness::design::FourStateVector {
            gold: vector.gate,
            ..*vector
        }]
        .into_boxed_slice(),
    );
    let pair = Pair {
        four_state: tampered,
        ..*pair
    };
    assert!(matches!(
        check::check_four_state(&pair),
        Err(check::FourStateError::Mismatch { .. })
    ));
}

#[test]
fn equivalent_rewrites_record_their_own_unknown_propagation() {
    let mux = corpus::get("mux4").expect("fixture");
    let vector = mux
        .four_state
        .iter()
        .find(|vector| vector.name == "conflicting_data_under_unknown_select")
        .expect("vector");
    assert_eq!(
        logic::signals(vector.gold).unwrap()["y"],
        "1'b1".parse().unwrap()
    );
    assert_eq!(
        logic::signals(vector.gate).unwrap()["y"],
        "1'bx".parse().unwrap()
    );
    let vector = mux
        .four_state
        .iter()
        .find(|vector| vector.name == "high_impedance_data_under_known_select")
        .expect("vector");
    assert_eq!(
        logic::signals(vector.gold).unwrap()["y"],
        "1'bz".parse().unwrap()
    );
    assert_eq!(
        logic::signals(vector.gate).unwrap()["y"],
        "1'bx".parse().unwrap()
    );
}

#[test]
fn every_fixture_exercises_unknown_and_high_impedance_inputs() {
    for pair in corpus::ALL.iter() {
        assert!(pair.four_state.len() >= 3, "{}", pair.name);
        let literals: Vec<&str> = pair
            .four_state
            .iter()
            .flat_map(|vector| vector.inputs.iter().map(|(_, value)| *value))
            .collect();
        assert!(
            literals.iter().any(|value| value.contains('x')),
            "{}",
            pair.name
        );
        assert!(
            literals.iter().any(|value| value.contains('z')),
            "{}",
            pair.name
        );
    }
}

#[test]
fn verilog_headers_match_the_evaluated_ports() {
    for pair in corpus::ALL.iter() {
        for design in [pair.gold, pair.gate] {
            let declared = formal_lec_harness::verilog::ports(design.source, design.module)
                .expect("ANSI port list");
            let declared: Vec<_> = declared
                .iter()
                .map(|port| (port.name.as_str(), port.direction, port.width))
                .collect();
            let modeled: Vec<_> = design
                .ports
                .iter()
                .map(|port| (port.name, port.direction, port.width))
                .collect();
            assert_eq!(declared, modeled, "{}.{}", pair.name, design.module);
        }
    }
}

#[test]
fn mismatched_port_widths_are_reported() {
    static WIDE: &[Port] = &[
        Port {
            name: "a",
            direction: Direction::Input,
            width: 9,
        },
        Port {
            name: "b",
            direction: Direction::Input,
            width: 8,
        },
        Port {
            name: "cin",
            direction: Direction::Input,
            width: 1,
        },
        Port {
            name: "sum",
            direction: Direction::Output,
            width: 8,
        },
        Port {
            name: "cout",
            direction: Direction::Output,
            width: 1,
        },
    ];
    let adder = corpus::get("adder8").expect("fixture");
    let pair = Pair {
        gold: Design {
            ports: WIDE,
            ..adder.gold
        },
        ..*adder
    };
    assert_eq!(
        pair.check_interface(),
        Err(formal_lec_harness::design::InterfaceMismatch::Width {
            port: "a".to_string(),
            gold: 9,
            gate: 8
        })
    );
    assert!(matches!(
        check::classify(&pair, &Limits::default()),
        Err(CheckError::Interface(_))
    ));
}
