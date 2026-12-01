---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Surface names resolve through q:Name atoms in the encoding scope

A constant name in the Metastrudel DSL resolves, in a fixed order, to a shipped name, an explicit id, a `q:Name` atom of the encoding scope, or a predicate of the library; printing reverses the same table.

## Context and Problem Statement

The lean-elpi AST names constants by string, but a stored query holds element ids (predesign §12, open question 8). A name such as `owns` or `team42` has to become an id when a query is encoded, and an id has to become text when a query is printed.

The kernel has no name attribute. A user Attribute such as `name` lives in the Schema layer, so it cannot annotate a Schema type: the layer rule rejects a Schema link on a Schema subject. Elpi reads an identifier that starts with an upper-case letter as a variable, so glossary names like `Context` cannot be written as constants.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="q-name-atoms" outcome="chosen">

A constant name resolves by the first rule that applies. (1) A shipped name: the prelude as `meta.<name>` (`meta.context`, `meta.sub_of`), the `q:` vocabulary as `q.<name>`, and the shipped predicates and builtins by their Elpi spelling (`of`, `=`, `!`). (2) An explicit id, `metastrudel.ref "<32 hex digits>"`. (3) A `q:Name` atom that is a member of the encoding scope (by default the library context): a content-addressed Data atom with key links `q:symbol` (the name) and `q:target` (the element). Two such atoms with one symbol and different targets make the name ambiguous, which is an error. (4) In predicate position, a predicate of the library (see [ADR 0042](0042-predicates-are-keyed-by-home-name-and-arity.md)). (5) As the head of a compound term, a function symbol of the library. Anything else is an `unknown-name` error. Printing writes a name only when it resolves back to the same id, and `metastrudel.ref` otherwise.

</option>

<option id="name-attribute" outcome="rejected">

A `name` attribute on each element, looked up in scope. A Schema-layer attribute cannot name a Schema type, and a Meta attribute would extend Meta, which clients cannot do in v1.

</option>

<option id="explicit-ids-only" outcome="rejected">

Only explicit ids. Every query would be unreadable, and printing could never show a name.

</option>

<option id="global-names" outcome="rejected">

Names looked up over the scope All. The same name would resolve differently as unrelated data arrives in other contexts, so the same text could encode to a different query a day later.

</option>

## Decision Outcome

Chosen option: "q-name-atoms". The library is where names live: a query sees the names its scope holds and nothing else. The encoder in Lean stays pure; Rust supplies the name table (symbol, target id, target's declared type) read from the view.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Renaming is asserting a new `q:Name`; stored queries hold ids and do not change. Encoding depends only on the text, the home and the table, so a test can pin it.

</consequence>

<consequence kind="bad">

Users declare the names a library uses (`q:Name` atoms) before they can write queries with them, and a name that appears both as a `q:Name` and as a library predicate prints as an explicit id.

</consequence>

<consequence kind="risk">

An unknown constant is an error, not a fresh symbol. A λProlog program that uses bare constants as data must declare them, or write them as function symbols applied to arguments.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amendment note (round 3, QC-09): rule (4) never fails. A name in predicate position that no earlier rule resolves always becomes the library predicate of that name and arity, and `encode` emits its `q:Pred`; a typo there makes a predicate with no clauses, which the reasoning milestone reports as `unknown-predicate` when it is called. Unary typing sugar and link-type sugar apply only in body positions, never to a clause head.

- motivated_by:: [[tg.md/adr/0032-stored-query-homes-and-vocabulary-ids]] {weight: primary}
- motivated_by:: [[constraints#Constraints#lean-elpi platform]] {weight: secondary, note: "names are strings in the Host AST"}
