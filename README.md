# paraconsistent-logic

[![CI](https://github.com/moenarch-research/paraconsistent-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/paraconsistent-logic/actions/workflows/ci.yml)

Logics in which a contradiction does not entail everything: Priest’s logic of paradox LP and the first-degree entailment FDE of Belnap and Dunn, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/paraconsistent-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/paraconsistent-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ParaconsistentLogic.DeMorgan`](ParaconsistentLogic/DeMorgan.lean) | De Morgan algebras; the four truth values as pairs (told true, told false), with the order of truth and the order of information |
| [`ParaconsistentLogic.Semantics`](ParaconsistentLogic/Semantics.lean) | valuations and consequence for five systems: FDE, LP, K₃, classical logic, and the common part of LP and K₃; contraposition; Dunn’s relational semantics agrees with the functional one |
| [`ParaconsistentLogic.Paraconsistency`](ParaconsistentLogic/Paraconsistency.lean) | explosion, modus ponens and disjunctive syllogism hold exactly in the systems without gluts; LP has the classical tautologies; variable sharing for FDE; classical recapture; inconsistent theories that are not trivial |
| [`ParaconsistentLogic.ThreeValued`](ParaconsistentLogic/ThreeValued.lean) | LP and K₃ by three-valued tables; their common part is the logic of the order of the three values and is more than FDE |
| [`ParaconsistentLogic.Calculus`](ParaconsistentLogic/Calculus.lean) | a cut-free sequent calculus for all five systems, sound and complete, also for infinite sets; admissibility of cut; FDE is sound for all De Morgan algebras |

All five systems are values of one type `System`, which says whether atoms may be gluts (both true and false), whether they may be gaps (neither), and whether one valuation may have both. For finitely many atoms, entailment and derivability can be settled with `by decide`.

For example:

```lean
theorem System.derivable_iff {Γ Δ : Multiset (Formula Atom)} :
    L.Derivable Γ Δ ↔ L.EntailsSome {φ | φ ∈ Γ} {φ | φ ∈ Δ}
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ParaconsistentLogic"
git = "https://github.com/moenarch-research/paraconsistent-logic"
rev = "v0.1.0"
```

Then `import ParaconsistentLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language is propositional, with negation, conjunction and disjunction. The conditional is the material one, `∼φ ⋎ ψ`. Paraconsistent logics with a primitive conditional, such as RM3 or da Costa’s systems, are not covered.

FDE is sometimes called the common part of K₃ and LP. This is not correct for the consequence relations: `p ⋏ ∼p` entails `q ⋎ ∼q` in both logics and not in FDE. A. P. Hazen and F. J. Pelletier point this out. The library proves it, and it treats the common part as a system of its own, `RMfde`. The name refers to the first-degree fragment of R-mingle. That the two agree is known from the literature and not proved here.

Completeness is proved by way of countermodels. Cut is shown to be admissible through completeness, not by a syntactic cut elimination.

## Related work

* [linglib](https://github.com/linglib-community/linglib), a library for linguistics, has the consequence relations of LP and K₃ from one three-valued evaluation, their duality, the failure of explosion in LP, consequence with different standards for premises and conclusions, and bilattices. It has no first-degree entailment and no calculus for these logics.
* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, has da Costa’s logic Cω, which has an implication of its own, with completeness for Fidel structures. It also has Belnap’s four values with both orders and additional connectives, and in a companion repository first-degree entailment with the equivalence of Belnap’s semantics and the one with Routley’s star. This library has no logic of da Costa’s kind and no Routley star. It has a calculus and compares five systems.
* [cslib-frontier](https://github.com/cslib-community/cslib-frontier) treats a logic with many truth values between true and false, of which LP’s three values are a special case, and shows that it is not explosive.
* [tollens](https://github.com/marcodelpin/tollens), a collection of formalised philosophical arguments, defines LP by its tables and shows that explosion and disjunctive syllogism fail.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## Origin

Written for moenarch-research.

## References

* A. R. Anderson and N. D. Belnap, *Entailment: The Logic of Relevance and Necessity*, vol. 1 (1975)
* J. Beall, *Multiple-conclusion LP and default classicality*, The Review of Symbolic Logic 4 (2011)
* N. D. Belnap, *A useful four-valued logic* (1977)
* J. M. Dunn, *Intuitive semantics for first-degree entailments and “coupled trees”*, Philosophical Studies 29 (1976)
* A. P. Hazen and F. J. Pelletier, *K3, Ł3, LP, RM3, A3, FDE, M: How to Make Many-Valued Logics Work for You* (2017), arXiv:1711.05816
* G. Priest, *The logic of paradox*, Journal of Philosophical Logic 8 (1979)

## Licence

[Apache 2.0](LICENSE)
