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

/-- Conflation: a glut and a gap change places, the classical values stay. It is its own inverse,
keeps the order of truth and turns the order of information around. -/
example : conflation t = t ∧ conflation f = f ∧ conflation b = n ∧ conflation n = b ∧
    (∀ x, conflation (conflation x) = x) ∧ (∀ x : Four, conflation xᶜ = (conflation x)ᶜ) ∧
    (∀ x y, conflation x ≤ conflation y ↔ x ≤ y) ∧
    ∀ x y, InfoLE (conflation x) (conflation y) ↔ InfoLE y x := by decide

/-- The four values as pairs. The operations of the lattice are those of the product, and negation
exchanges the two parts. -/
example : orderIso t = (true, .toDual false) ∧ orderIso f = (false, .toDual true) ∧
    orderIso b = (true, .toDual true) ∧ orderIso.symm (false, .toDual false) = n ∧
    (∀ x y, orderIso (x ⊓ y) = orderIso x ⊓ orderIso y) ∧
    (∀ x y, orderIso (x ⊔ y) = orderIso x ⊔ orderIso y) ∧
    ∀ x : Four, orderIso xᶜ = ((orderIso x).2.ofDual, .toDual (orderIso x).1) := by decide

/-- The two ways to read three values as four. Both keep the order and negation. They agree on the
ends and differ in the middle, and conflation takes one to the other. -/
example : ofThreeGap 0 = f ∧ ofThreeGap 1 = n ∧ ofThreeGap 2 = t ∧
    ofThreeGlut 0 = f ∧ ofThreeGlut 1 = b ∧ ofThreeGlut 2 = t ∧
    (∀ x y, ofThreeGap x ≤ ofThreeGap y ↔ x ≤ y) ∧
    (∀ x y, ofThreeGlut x ≤ ofThreeGlut y ↔ x ≤ y) ∧
    (∀ x, ofThreeGap x.rev = (ofThreeGap x)ᶜ) ∧ (∀ x, ofThreeGlut x.rev = (ofThreeGlut x)ᶜ) ∧
    ∀ x, conflation (ofThreeGap x) = ofThreeGlut x := by decide

/-- In a De Morgan algebra complement need not satisfy `x ⊓ xᶜ ≤ y ⊔ yᶜ`. In the three values it
does. -/
example : ¬ (∀ x y : Four, x ⊓ xᶜ ≤ y ⊔ yᶜ) ∧ ∀ x y : Fin 3, min x x.rev ≤ max y y.rev := by decide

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

/-! ### Theories -/

/-- The consequences of `p` and `∼p`: in `LP` this is a theory with `p ⋏ ∼p` in it and without `q`.
In `K3` it contains every formula. -/
example : p ⋏ ∼p ∈ consequences LP {p, ∼p} ∧ q ⋎ ∼q ∈ consequences LP {p, ∼p} ∧
    q ∉ consequences LP {p, ∼p} ∧ consequences K3 {p, ∼p} = Set.univ := by
  have key : ∀ L : System, ∀ φ : Formula (Fin 2), φ ∈ consequences L {p, ∼p} ↔
      L.Entails ↑({p, ∼p} : Finset (Formula (Fin 2))) φ := fun L φ => by
    simp [consequences]
  refine ⟨(key _ _).mpr (by decide), (key _ _).mpr (by decide), (key _ _).not.mpr (by decide),
    Set.eq_univ_of_forall fun φ v hv h => ?_⟩
  have h₁ : (v 0).toldTrue := h p (.inl rfl)
  have h₂ : (v 0).toldFalse := h (∼p) (.inr rfl)
  exact absurd (Four.ext h₁ h₂) (admits_k3.mp hv 0)

/-- Without premises nothing follows in `FDE`, and the valid formulas follow in every system. The
premises alone are no theory. -/
example : consequences FDE (∅ : Set (Formula (Fin 2))) = ∅ ∧
    (∀ (L : System) (φ : Formula (Fin 2)), φ ∈ consequences L ∅ ↔ L.Valid φ) ∧
    ¬ FDE.IsTheory ({p} : Set (Formula (Fin 2))) := by
  refine ⟨Set.eq_empty_of_forall_notMem fun φ h => not_fde_valid φ (entails_empty.mp h),
    fun _ _ => entails_empty, fun h => ?_⟩
  have : p ⋎ q ∈ ({p} : Set (Formula (Fin 2))) := h _ fun v _ hv => by
    have : (v 0).toldTrue = true := hv p rfl
    simp [this]
  exact absurd (Set.mem_singleton_iff.mp this) (by decide)

/-- The instances of excluded middle for atoms. In a gap they are not true, and one of them is
enough to get from `p` to `q ⋎ ∼q` in `K3`. -/
example : q ⋎ ∼q ∈ atomicExcludedMiddle (Fin 2) ∧ ∼q ⋎ q ∉ atomicExcludedMiddle (Fin 2) ∧
    (p ⋏ q) ⋎ ∼(p ⋏ q) ∉ atomicExcludedMiddle (Fin 2) ∧ ¬ K3.Entails {p} (q ⋎ ∼q) ∧
    K3.EntailsSome ({p} ∪ atomicExcludedMiddle (Fin 2)) {q ⋎ ∼q} := by
  refine ⟨⟨1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, h⟩; cases h
  · rintro ⟨a, h⟩; cases h
  · rw [← derivable_singleton_iff]; decide
  · exact fun v _ h => ⟨_, rfl, h _ (.inr ⟨1, rfl⟩)⟩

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
