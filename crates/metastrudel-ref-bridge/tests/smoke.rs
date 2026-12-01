#[test]
fn serve_answers_a_request() {
    let r = metastrudel_ref_bridge::ask(
        &serde_json::json!({"format": 1, "commits": [{"tx": "100", "delta": []}]}),
    );
    assert_eq!(r["commits"][0]["result"]["ok"]["tx"], "0");
}
