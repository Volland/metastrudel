// A store cannot build a CheckedDelta itself: only kernel::commit can.
fn main() {
    let _ = metastrudel_core::CheckedDelta { closes: vec![], versions: vec![], t: 0, checker: String::new() };
}
