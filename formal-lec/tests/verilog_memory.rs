//! What the Verilog reader holds while it reads an expression. The test has
//! a file to itself because it installs a global allocator.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use formal_lec::frontend::verilog::Design;

thread_local! {
    /// The bytes this thread holds, and the most it has held.
    static LIVE: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

struct Counting;

fn count(bytes: isize) {
    // A thread that is being torn down has no counter left to update.
    let _ = LIVE.try_with(|live| {
        let (now, peak) = live.get();
        live.set((now + bytes, peak.max(now + bytes)));
    });
}

// SAFETY: every request goes to `System` unchanged; the counter allocates
// nothing.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(layout.size() as isize);
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        count(-(layout.size() as isize));
        System.dealloc(pointer, layout)
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The most bytes held, above those held before, while `text` is parsed.
fn peak_of_parsing(text: &str) -> isize {
    let before = LIVE.with(|live| {
        let (now, _) = live.get();
        live.set((now, now));
        now
    });
    let design = Design::parse(text);
    let peak = LIVE.with(|live| live.get().1);
    assert!(design.is_ok());
    peak - before
}

/// A scalar target reads one bit of each operand, so the width of an operand
/// must not show in what the parse holds.
#[test]
fn an_operand_takes_no_storage_for_the_bits_that_are_not_read() {
    for operand in ["a", "a[65535:0]", "65536'b0", "65536'h1"] {
        let source = vec![operand; 64].join(" & ");
        let peak = peak_of_parsing(&format!(
            "module t (input [65535:0] a, output y);\n  assign y = {{{source}}};\nendmodule\n"
        ));
        // Holding all 64 operands bit by bit would take 4 MiB at the least.
        assert!(peak < 1 << 19, "{operand}: {peak} bytes");
    }
}
