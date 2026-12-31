/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ParaconsistentLogic
import Mathlib.Tactic.DeriveFintype

/-!
# Two witnesses contradict each other

A car accident. The first witness says that the light was red. The second says that it was not. Both
say that it was raining. All of this is written into the police file.

Now somebody argues: “The file says that the light was red. So it is right that *the light was red
or the driver was drunk*. But the file also says that the light was not red. So the driver was
drunk.” Nobody has said anything about the driver. In the same way one could show that the driver
was sober, or that the judge is a penguin.

In classical logic there is nothing wrong with this argument. From a contradiction *everything*
follows. This is called **explosion**. A logic without explosion is called **paraconsistent**. It is
needed wherever information comes from several sources, and one wants to go on reasoning before the
contradiction is resolved.
-/

namespace ParaconsistentLogicTest.Tour

open ParaconsistentLogic System Four

/-!
# “Told true” and “told false” are two questions

The file cannot tell us what is true. It can tell us what somebody has said. So ask two questions
about each sentence: has it been told true? Has it been told false? There are four possible answers,
and Nuel Belnap proposed in 1977 to let a computer calculate with them.

```figure
n (0,0) "n" "told nothing"
t (-1.25,-1.1) "t" "told true"
f (1.25,-1.1) "f" "told false"
b (0,-2.2) "b" "told both" .mark
n -> t
n -> f
t -> b
f -> b
caption: Each arrow is a new report. Nothing is taken back, so the way leads only up.
```
-/

/-- What the file is about. -/
inductive Claim
  | red | rain | drunk
  deriving DecidableEq, Fintype

/-- What the file has been told. -/
def file : Claim → Four
  | .red => b
  | .rain => t
  | .drunk => n

abbrev red : Formula Claim := .atom .red
abbrev rain : Formula Claim := .atom .rain
abbrev drunk : Formula Claim := .atom .drunk

/-!
“Not” exchanges the two answers. “`p` and `q`” is told true if both parts are, and told false if one
of them is. “Or” works the other way round. In formulas `∼` is “not”, `⋏` is “and”, `⋎` is “or”.
-/

example : (red ⋏ ∼red).eval file = b := rfl

example : (red ⋏ rain).eval file = b := rfl

example : (rain ⋎ drunk).eval file = t := rfl

example : (drunk ⋎ ∼drunk).eval file = n := rfl

/-!
# The contradiction stays where it is

A conclusion **follows** from premises if it is told true whenever all premises are told true. This
is **first-degree entailment**, `FDE`. For finitely many atoms Lean can try all cases and decide
whether something follows.
-/

/-- In the logic `L`, the sentence `φ` follows from the sentences in `Γ`. -/
abbrev Follows (L : System) (Γ : Finset (Formula Claim)) (φ : Formula Claim) : Prop :=
  L.Entails ↑Γ φ

/-- That the driver was drunk does not follow from the file. -/
example : ¬ Follows FDE {red, ∼red, rain} drunk := by decide

/-- But what does not depend on the contradiction can still be used. -/
example : Follows FDE {red, ∼red, rain} (rain ⋏ (rain ⋎ drunk)) := by decide

/-!
More is true. If `ψ` follows from `φ` in this logic, then the two speak about something in common:
there is an atom that occurs in both. So nothing about the driver follows from sentences about the
light.
-/

example {Atom : Type} {φ ψ : Formula Atom} (h : FDE.Entails {φ} ψ) :
    ∃ a, a ∈ φ.atoms ∧ a ∈ ψ.atoms :=
  exists_mem_atoms_of_fde_entails h

/-!
# Which step of the argument was wrong?

The argument has two steps. “Red, therefore red or drunk” is in order. The mistake is in the second:
“red or drunk, not red, therefore drunk”. It looks harmless. But if `red` is told both true and
false, then both premises are told true, by the light alone.
-/

example : Follows FDE {red} (red ⋎ drunk) := by decide

example : ¬ Follows FDE {red ⋎ drunk, ∼red} drunk := by decide

/-!
This is the price. Whoever gives up explosion has to give up this step as well. A `System` in the
library says which of the values `b` (a **glut**) and `n` (a **gap**) an atom may have. In each of
them explosion and this step stand or fall together, and they stand exactly if there are no gluts:

| System | Values of the atoms | Explosion | “`p` or not `p`” |
| --- | --- | --- | --- |
| `CL`, classical | `t f` | yes | yes |
| `K3`, Kleene | `t f n` | yes | no |
| `LP`, Priest | `t f b` | no | yes |
| `FDE`, Belnap and Dunn | `t f b n` | no | no |
-/

example (L : System) {Atom : Type} {p q : Atom} (hpq : p ≠ q) :
    L.Entails {.atom p, ∼(.atom p)} (.atom q) ↔ L.gluts = false :=
  explosion_iff hpq

example (L : System) {Atom : Type} {p q : Atom} (hpq : p ≠ q) :
    L.Entails {.atom p ⋎ .atom q, ∼(.atom p)} (.atom q) ↔ L.gluts = false :=
  disjunctiveSyllogism_iff hpq

/-!
# All laws remain, but not all conclusions

Is much of logic lost? Graham Priest's logic `LP` gives a surprising answer. Its laws, the formulas
that are told true in every case, are exactly the laws of classical logic. Even “not both `p` and
not `p`” is among them. The two logics differ only in what follows from what.
-/

example {Atom : Type} {φ : Formula Atom} : LP.Valid φ ↔ CL.Valid φ := lp_valid_iff

/-!
And one can say what is missing. If `drunk` follows classically from some premises, then in `LP`
there follows: `drunk`, or one of the atoms in the premises is in contradiction. So whoever can rule
out such contradictions may use classical logic again. (`EntailsSome` allows several conclusions, of
which at least one has to hold.)
-/

/-- In the logic `L`, at least one sentence in `Δ` holds if all sentences in `Γ` do. -/
abbrev FollowsSome (L : System) (Γ Δ : Finset (Formula Claim)) : Prop :=
  L.EntailsSome (Γ : Set (Formula Claim)) (Δ : Set (Formula Claim))

example : FollowsSome LP {red ⋎ drunk, ∼red} {drunk, red ⋏ ∼red} := by decide

/-- The general theorem, due to Jc Beall. -/
example {Atom : Type} {Γ Δ : Set (Formula Atom)} : CL.EntailsSome Γ Δ ↔
    LP.EntailsSome Γ (Δ ∪ {ψ | ∃ φ ∈ Γ, ∃ a ∈ φ.atoms, ψ = .atom a ⋏ ∼(.atom a)}) :=
  cl_entailsSome_iff_lp_atoms

/-!
# A remark that is often repeated and not correct

`LP` allows gluts, `K3` allows gaps, `FDE` allows both. So one can read that `FDE` is what `LP` and
`K3` have in common. It is less than that. “From a contradiction about the light it follows that the
driver was drunk or not drunk” is correct in `LP`, because there the conclusion is a law. It is
correct in `K3`, because there the premise is never told true. In `FDE` it is not correct. The file
above is the counterexample: it has a glut and a gap at the same time.
-/

example : Follows LP {red ⋏ ∼red} (drunk ⋎ ∼drunk) ∧
    Follows K3 {red ⋏ ∼red} (drunk ⋎ ∼drunk) ∧
    ¬ Follows FDE {red ⋏ ∼red} (drunk ⋎ ∼drunk) := by
  decide

/-!
A. P. Hazen and Francis Jeffry Pelletier have pointed this out. In the library the common part is a
system of its own, `RMfde`.

For each of the systems there is also a calculus of proofs in which one can derive exactly what
follows.
-/

example {Atom : Type} {L : System} {Γ Δ : Multiset (Formula Atom)} :
    L.Derivable Γ Δ ↔ L.EntailsSome {φ | φ ∈ Γ} {φ | φ ∈ Δ} :=
  derivable_iff

end ParaconsistentLogicTest.Tour
