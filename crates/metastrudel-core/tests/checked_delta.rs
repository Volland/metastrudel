// @tg: verifies:: [[openspec:store#Commit order is fixed by the kernel]] {level: unit}
#[test]
fn checked_delta_cannot_be_built_outside_the_kernel() {
    trybuild::TestCases::new().compile_fail("tests/compile_fail/*.rs");
}
