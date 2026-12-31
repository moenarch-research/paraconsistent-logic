/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ParaconsistentLogic

/-! Worked examples. -/

namespace ParaconsistentLogicTest

open ParaconsistentLogic System Four

/-! ### A database with conflicting reports -/

/-- Facts about a flight. -/
inductive Claim
  | delayed | boarding | gateOpen
  deriving DecidableEq

open Claim

/-- Two sources disagree about the delay, all agree that boarding has begun, and nobody has said
anything about the gate. -/
def reports : Claim → Four
  | delayed => b
  | boarding => t
  | gateOpen => n

example : ((Formula.atom delayed ⋏ ∼(.atom delayed)).eval reports) = b := rfl
example : ((Formula.atom delayed ⋏ .atom boarding).eval reports) = b := rfl
example : ((Formula.atom gateOpen ⋎ ∼(.atom gateOpen)).eval reports) = n := rfl

/-- A glut and a gap together: their conjunction is false only and their disjunction true only. -/
example : ((Formula.atom delayed ⋏ .atom gateOpen).eval reports) = f ∧
    ((Formula.atom delayed ⋎ .atom gateOpen).eval reports) = t := ⟨rfl, rfl⟩

/-- The conflict about the delay does not make the database say that the gate is open. -/
example : ¬ FDE.Entails {.atom delayed, ∼(.atom delayed), .atom boarding} (.atom gateOpen) :=
  fun h => absurd (h reports (admits_fde _) (by rintro _ (rfl | rfl | rfl) <;> rfl))
    (show ¬ (n : Four).toldTrue by decide)

/-- What the database says is a theory of `FDE`. It is inconsistent, and it is not trivial. -/
example : let T : Set (Formula Claim) := {φ | (φ.eval reports).toldTrue}
    FDE.IsTheory T ∧ Inconsistent T ∧ T ≠ Set.univ :=
  ⟨isTheory_toldTrue (admits_fde _), ⟨.atom delayed, rfl, rfl⟩, fun h =>
    absurd (h.symm ▸ Set.mem_univ (Formula.atom gateOpen) :
      Formula.atom gateOpen ∈ {φ : Formula Claim | (φ.eval reports).toldTrue}) (by decide)⟩

/-- Boarding is not in conflict, so modus ponens may be used on it. -/
example (ψ : Formula Claim) (h : ((Formula.atom boarding ⇒ ψ).eval reports).toldTrue) :
    (ψ.eval reports).toldTrue :=
  modusPonens_of_ne_glut (φ := .atom boarding) (by decide) rfl h

/-! ### The liar in LP -/

/-- A value for the liar sentence must agree with the value of its negation. Without gaps it is
both true and false. -/
example : ∀ x : Four, x ≠ n → (xᶜ = x ↔ x = b) := by decide

/-- A theory of `LP` that contains the liar and its negation, but not the atom `1 = 0`. -/
example : ∃ T : Set (Formula Bool), LP.IsTheory T ∧ Inconsistent T ∧ T ≠ Set.univ :=
  exists_inconsistent_nontrivial_theory_iff.mpr rfl

/-! ### Derivations -/

section

variable {Atom : Type} (φ ψ χ : Formula Atom)

/-- One half of distributivity, derived in the calculus. -/
example : FDE.Derivable {φ ⋏ (ψ ⋎ χ)} {(φ ⋏ ψ) ⋎ (φ ⋏ χ)} := by
  refine .conjL (Γ := 0) (.disjR (Δ := 0) ?_)
  rw [Multiset.cons_swap]
  refine .disjL ?_ ?_
  · refine .conjR ?_ (.ax ψ _ _)
    rw [Multiset.cons_swap]; exact .ax φ _ _
  · rw [Multiset.cons_swap (φ ⋏ ψ)]
    refine .conjR ?_ (.ax χ _ _)
    rw [Multiset.cons_swap]; exact .ax φ _ _

/-- A De Morgan law, derived in the calculus. -/
example : FDE.Derivable {∼(φ ⋏ ψ)} {∼φ ⋎ ∼ψ} := by
  refine .disjR (Δ := 0) (.negConjL (Γ := 0) (.ax _ _ _) ?_)
  rw [Multiset.cons_swap]; exact .ax _ _ _

/-- Modus ponens in `K3`. The branch with `φ` and `∼φ` closes because there are no gluts. -/
example : K3.Derivable {∼φ ⋎ ψ, φ} {ψ} :=
  .disjL (Γ := {φ}) (by rw [← Multiset.cons_zero φ, Multiset.cons_swap]; exact .noGlut rfl φ 0 _)
    (.ax ψ {φ} 0)

end

/-! ### De Morgan algebras -/

/-- Entailments of `FDE` hold as inequalities in every De Morgan algebra, for example among sets. -/
example {X : Type} (A B C : Set X) : A ⊓ (B ⊔ C) ≤ (A ⊓ B) ⊔ (A ⊓ C) := by
  let p : Fin 3 → Formula (Fin 3) := .atom
  have h : FDE.Derivable {p 0 ⋏ (p 1 ⋎ p 2)} {p 0 ⋏ p 1 ⋎ p 0 ⋏ p 2} := by decide
  rw [derivable_singleton_iff] at h
  exact h.eval_le ![A, B, C]

/-! ### Recapture -/

/-- Classically `q` follows from `p` and `p ⇒ q`. In `LP` what follows is that `q` holds or that
some atom is in contradiction. -/
example {Atom : Type} (p q : Formula Atom) :
    LP.EntailsSome {p, p ⇒ q} ({q} ∪ atomicContradictions Atom) :=
  cl_entailsSome_iff_lp.mp (entailsSome_singleton.mpr (entails_modusPonens rfl p q))

/-- By Beall's theorem the contradiction can be looked for among the atoms of the premises. From
`p` and `p ⇒ q` it follows in `LP` that `q` holds, or `p ⋏ ∼p`, or `q ⋏ ∼q`. -/
example : LP.EntailsSome {.atom 0, .atom 0 ⇒ .atom 1} {.atom 1, .atom 0 ⋏ ∼(.atom 0),
    (.atom 1 ⋏ ∼(.atom 1) : Formula (Fin 2))} := fun v hv h => by
  obtain ⟨ψ, hψ | ⟨_, _, a, _, rfl⟩, hT⟩ := cl_entailsSome_iff_lp_atoms.mp
    (entailsSome_singleton.mpr (entails_modusPonens rfl (.atom 0) (.atom 1))) v hv h
  · exact ⟨ψ, .inl hψ, hT⟩
  · match a with
    | 0 => exact ⟨_, .inr (.inl rfl), hT⟩
    | 1 => exact ⟨_, .inr (.inr rfl), hT⟩

end ParaconsistentLogicTest
