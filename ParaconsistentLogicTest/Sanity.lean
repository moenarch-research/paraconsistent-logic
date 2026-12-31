/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ParaconsistentLogic

/-! Positive and negative instances of the central definitions, and non-vacuity of the theorems. -/

namespace ParaconsistentLogicTest

open ParaconsistentLogic System Four

abbrev p : Formula (Fin 2) := .atom 0
abbrev q : Formula (Fin 2) := .atom 1

/-! ### The four values -/

/-- The truth table of Belnap's conjunction and disjunction at the two middle values. -/
example : (b : Four) ⊓ n = f ∧ (b : Four) ⊔ n = t ∧ (b : Four)ᶜ = b ∧ (n : Four)ᶜ = n ∧
    (t : Four)ᶜ = f := by decide

/-- The order of truth is not linear, and neither is the order of information. -/
example : ¬ (b : Four) ≤ n ∧ ¬ (n : Four) ≤ b ∧ ¬ InfoLE t f ∧ ¬ InfoLE f t := by decide

/-- `f` is least and `t` greatest in the order of truth, `n` least and `b` greatest in the order of
information. -/
example : (∀ x : Four, f ≤ x ∧ x ≤ t) ∧ ∀ x : Four, InfoLE n x ∧ InfoLE x b := by decide

/-- The four values are not a Boolean algebra with this negation: excluded middle fails at `b`. -/
example : (b : Four) ⊔ bᶜ ≠ ⊤ ∧ (b : Four) ⊓ bᶜ ≠ ⊥ := by decide

/-- Conjunction and disjunction are the greatest lower and the least upper bound. -/
example : ∀ x y z : Four, (z ≤ x ⊓ y ↔ z ≤ x ∧ z ≤ y) ∧ (x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z) := by decide

/-- All connectives are monotone in the order of information. -/
example : ∀ x x' y y' : Four, InfoLE x x' → InfoLE y y' →
    InfoLE xᶜ x'ᶜ ∧ InfoLE (x ⊓ y) (x' ⊓ y') ∧ InfoLE (x ⊔ y) (x' ⊔ y') := by decide

/-- On the classical values the operations are those of `Bool`. -/
example : let c : Bool → Four := fun x => ⟨x, !x⟩
    ∀ x y, c (!x) = (c x)ᶜ ∧ c (x && y) = c x ⊓ c y ∧ c (x || y) = c x ⊔ c y := by decide

/-! ### Valuations -/

/-- Each of the conditions on valuations is satisfiable, and none of them is trivial. -/
example : CL.Admits (fun _ : Bool => t) ∧
    LP.Admits (fun _ : Bool => b) ∧ ¬ K3.Admits (fun _ : Bool => b) ∧
    K3.Admits (fun _ : Bool => n) ∧ ¬ LP.Admits (fun _ : Bool => n) ∧
    RMfde.Admits (fun _ : Bool => b) ∧ RMfde.Admits (fun _ : Bool => n) ∧
    ¬ RMfde.Admits (fun x : Bool => if x then b else n) ∧
    FDE.Admits (fun x : Bool => if x then b else n) := by decide

/-- On two atoms there are 16 valuations. `RMfde` excludes the two that mix a glut with a gap. -/
example : ([FDE, RMfde, LP, K3, CL].map fun L =>
    (Finset.univ.filter fun v : Fin 2 → Four => L.Admits v).card) = [16, 14, 9, 9, 4] := by
  decide

/-! ### Tables of LP and K₃

The three-valued tables, written out as in the literature with 0, 1, 2 for false, middle, true. -/

example : let e := fun φ : Formula (Fin 2) => fun x y => φ.evalThree ![x, y]
    (∀ x y, e (.atom 0 ⋏ .atom 1) x y = ![![0, 0, 0], ![0, 1, 1], ![0, 1, 2]] x y) ∧
    (∀ x y, e (.atom 0 ⋎ .atom 1) x y = ![![0, 1, 2], ![1, 1, 2], ![2, 2, 2]] x y) ∧
    (∀ x y, e (∼(.atom 0)) x y = ![2, 1, 0] x) ∧
    (∀ x y, e (.atom 0 ⇒ .atom 1) x y = ![![2, 2, 2], ![1, 1, 2], ![0, 1, 2]] x y) := by decide

/-! ### Relational semantics -/

/-- An atom related to both values and an atom related to none. -/
example : let ρ : Bool → Bool → Prop := fun a _ => a = true
    Relates ρ (.atom true ⋏ ∼(.atom true)) true ∧ Relates ρ (.atom true ⋏ ∼(.atom true)) false ∧
      ¬ Relates ρ (.atom false ⋎ ∼(.atom false)) true ∧
      ¬ Relates ρ (.atom false ⋎ ∼(.atom false)) false := by
  simp [Relates]

/-- Explosion refuted in the relational semantics. -/
example : ¬ LP.Entails {.atom true, ∼(.atom true)} (.atom false : Formula Bool) := fun h => by
  have := entails_iff_relational.mp h (fun a x => a = true ∨ x = false) (by simp [LP]) (by simp)
    (by simp [LP]) (by rintro _ (rfl | rfl) <;> simp [Relates])
  simp [Relates] at this

/-! ### The theorems are not vacuous -/

/-- The hypothesis `p ≠ q` of `explosion_iff` is needed. -/
example : LP.Entails {.atom (), ∼(.atom ())} (.atom () : Formula Unit) := .of_mem (by simp)

/-- With one atom a glut makes everything true, so `exists_inconsistent_nontrivial_theory_iff` needs
a second atom. -/
example (v : Unit → Four) (h₁ : (v ()).toldTrue) (h₂ : (v ()).toldFalse)
    (φ : Formula Unit) : (φ.eval v).toldTrue := by
  have : v = fun _ => b := funext fun _ => Four.ext h₁ h₂
  rw [this, eval_glut]

/-- Contraposition fails inside `LP`: `p` entails `q ⋎ ∼q`, but `∼(q ⋎ ∼q)` does not entail `∼p`.
The dual system `K3` is needed on the other side. -/
example : LP.Derivable {p} {q ⋎ ∼q} ∧ ¬ LP.Derivable {∼(q ⋎ ∼q)} {∼p} ∧
    K3.Derivable {∼(q ⋎ ∼q)} {∼p} := by decide

example : FDE.dual = FDE ∧ RMfde.dual = RMfde ∧ CL.dual = CL ∧ LP.dual = K3 ∧ K3.dual = LP := by
  decide

/-- Strong completeness for an infinite set of premises: one premise is enough. -/
example : ∃ Γ₀ Δ₀ : Multiset (Formula ℕ), (∀ φ ∈ Γ₀, φ ∈ Set.range Formula.atom) ∧
    (∀ ψ ∈ Δ₀, ψ ∈ ({.atom 7 ⋎ .atom 8} : Set (Formula ℕ))) ∧ FDE.Derivable Γ₀ Δ₀ :=
  entailsSome_iff_exists_derivable.mp fun v _ h =>
    ⟨_, rfl, by simp [show (v 7).toldTrue from h _ ⟨7, rfl⟩]⟩

/-- Variable sharing fails in `LP` and in `K3`. -/
example : LP.Derivable {p} {q ⋎ ∼q} ∧ K3.Derivable {p ⋏ ∼p} {q} := by decide

end ParaconsistentLogicTest
