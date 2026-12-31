/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ParaconsistentLogic.Semantics
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Multiset.Lattice
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Basic

/-!
# A sequent calculus for the five systems

`L.Derivable Γ Δ` is derivability of the sequent `Γ ⇒ Δ`, where `Γ` and `Δ` are multisets of
formulas. Negation is not moved across the arrow. Instead there are rules for negated formulas on
each side, as is usual for first-degree entailment. The systems have the same rules and differ in
their initial sequents:

* all systems have `φ, Γ ⇒ φ, Δ`;
* without gluts there is also `φ, ∼φ, Γ ⇒ Δ`;
* without gaps there is also `Γ ⇒ φ, ∼φ, Δ`;
* if gluts and gaps are not mixed there is also `φ, ∼φ, Γ ⇒ ψ, ∼ψ, Δ`.

There is no cut rule and no structural rule. The calculus is proved complete, and therefore cut and
weakening are admissible.

## Main results

* `System.derivable_iff`: soundness and completeness for finite sequents.
* `System.entailsSome_iff_exists_derivable`: strong completeness. An entailment between arbitrary
  sets holds iff a sequent between finite parts of them is derivable.
* `System.Derivable.cut`, `System.Derivable.mono`: admissible rules.
* `System.fde_derivable_le`: `FDE` is sound for all De Morgan algebras.
* `System.fde_entails_iff_forall_deMorgan`: an entailment of `FDE` is an inequality that holds in
  all De Morgan algebras. So the four values refute every inequality that some De Morgan algebra
  refutes.
-/

@[expose] public section

namespace ParaconsistentLogic

universe u v

variable {Atom : Type u}

open Formula Four

namespace System

/-- Derivability of sequents. -/
inductive Derivable (L : System) : Multiset (Formula Atom) → Multiset (Formula Atom) → Prop
  /-- A formula on both sides. -/
  | ax (φ : Formula Atom) (Γ Δ) : L.Derivable (φ ::ₘ Γ) (φ ::ₘ Δ)
  /-- A contradiction on the left, if there are no gluts. -/
  | noGlut (hL : L.gluts = false) (φ : Formula Atom) (Γ Δ) : L.Derivable (φ ::ₘ ∼φ ::ₘ Γ) Δ
  /-- Excluded middle on the right, if there are no gaps. -/
  | noGap (hL : L.gaps = false) (φ : Formula Atom) (Γ Δ) : L.Derivable Γ (φ ::ₘ ∼φ ::ₘ Δ)
  /-- A contradiction on the left and excluded middle on the right, if gluts and gaps are not
  mixed. -/
  | noMix (hL : L.mixed = false) (φ ψ : Formula Atom) (Γ Δ) :
      L.Derivable (φ ::ₘ ∼φ ::ₘ Γ) (ψ ::ₘ ∼ψ ::ₘ Δ)
  /-- Conjunction on the left. -/
  | conjL {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable (φ ::ₘ ψ ::ₘ Γ) Δ → L.Derivable (φ ⋏ ψ ::ₘ Γ) Δ
  /-- Conjunction on the right. -/
  | conjR {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable Γ (φ ::ₘ Δ) → L.Derivable Γ (ψ ::ₘ Δ) → L.Derivable Γ (φ ⋏ ψ ::ₘ Δ)
  /-- Disjunction on the left. -/
  | disjL {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable (φ ::ₘ Γ) Δ → L.Derivable (ψ ::ₘ Γ) Δ → L.Derivable (φ ⋎ ψ ::ₘ Γ) Δ
  /-- Disjunction on the right. -/
  | disjR {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable Γ (φ ::ₘ ψ ::ₘ Δ) → L.Derivable Γ (φ ⋎ ψ ::ₘ Δ)
  /-- Double negation on the left. -/
  | negNegL {φ : Formula Atom} {Γ Δ} : L.Derivable (φ ::ₘ Γ) Δ → L.Derivable (∼∼φ ::ₘ Γ) Δ
  /-- Double negation on the right. -/
  | negNegR {φ : Formula Atom} {Γ Δ} : L.Derivable Γ (φ ::ₘ Δ) → L.Derivable Γ (∼∼φ ::ₘ Δ)
  /-- Negated conjunction on the left. -/
  | negConjL {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable (∼φ ::ₘ Γ) Δ → L.Derivable (∼ψ ::ₘ Γ) Δ → L.Derivable (∼(φ ⋏ ψ) ::ₘ Γ) Δ
  /-- Negated conjunction on the right. -/
  | negConjR {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable Γ (∼φ ::ₘ ∼ψ ::ₘ Δ) → L.Derivable Γ (∼(φ ⋏ ψ) ::ₘ Δ)
  /-- Negated disjunction on the left. -/
  | negDisjL {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable (∼φ ::ₘ ∼ψ ::ₘ Γ) Δ → L.Derivable (∼(φ ⋎ ψ) ::ₘ Γ) Δ
  /-- Negated disjunction on the right. -/
  | negDisjR {φ ψ : Formula Atom} {Γ Δ} :
      L.Derivable Γ (∼φ ::ₘ Δ) → L.Derivable Γ (∼ψ ::ₘ Δ) → L.Derivable Γ (∼(φ ⋎ ψ) ::ₘ Δ)

variable {L : System}

private theorem exists_mem_cons_iff {φ : Formula Atom} {Δ : Multiset (Formula Atom)}
    {P : Formula Atom → Prop} : (∃ ψ ∈ φ ::ₘ Δ, P ψ) ↔ P φ ∨ ∃ ψ ∈ Δ, P ψ := by
  simp only [Multiset.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- `Holds v Γ Δ`: at the valuation `v`, if all of `Γ` is told true then some member of `Δ`
is. -/
def Holds (v : Atom → Four) (Γ Δ : Multiset (Formula Atom)) : Prop :=
  (∀ φ ∈ Γ, (φ.eval v).toldTrue) → ∃ ψ ∈ Δ, (ψ.eval v).toldTrue

/-- One of the formulas in `Δ` follows from `Γ` iff the sequent holds under every admitted
valuation. -/
theorem entailsSome_iff_holds {Γ Δ : Multiset (Formula Atom)} :
    L.EntailsSome {φ | φ ∈ Γ} {φ | φ ∈ Δ} ↔ ∀ v, L.Admits v → Holds v Γ Δ := Iff.rfl

/-! ### Soundness -/

/-- Soundness: a derivable sequent holds under every admitted valuation. -/
theorem Derivable.holds {Γ Δ : Multiset (Formula Atom)} (h : L.Derivable Γ Δ) {v : Atom → Four}
    (hv : L.Admits v) : Holds v Γ Δ := by
  have hv₁ (hL) (φ : Formula Atom) : φ.eval v ≠ b := hv.eval.1 hL φ
  have hv₂ (hL) (φ : Formula Atom) : φ.eval v ≠ n := hv.eval.2.1 hL φ
  have hv₃ (hL) : (∀ φ : Formula Atom, φ.eval v ≠ b) ∨ ∀ φ : Formula Atom, φ.eval v ≠ n :=
    hv.eval.2.2 hL
  have glut : ∀ x : Four, x.toldTrue → x.toldFalse → x = b := by decide
  have gap : ∀ x : Four, x ≠ n → x.toldTrue ∨ x.toldFalse := by decide
  induction h with
  | ax => intro h; simp_all
  | noGlut hL φ =>
    intro h
    simp only [Multiset.forall_mem_cons, toldTrue_neg] at h
    exact absurd (glut _ h.1 h.2.1) (hv₁ hL φ)
  | noGap hL φ =>
    intro _
    simp only [exists_mem_cons_iff, toldTrue_neg]
    have := gap _ (hv₂ hL φ)
    tauto
  | noMix hL φ ψ =>
    intro h
    simp only [Multiset.forall_mem_cons, exists_mem_cons_iff, toldTrue_neg] at *
    rcases hv₃ hL with h' | h'
    · exact absurd (glut _ h.1 h.2.1) (h' φ)
    · have := gap _ (h' ψ)
      tauto
  | conjL _ ih | negNegL _ ih | negDisjL _ ih =>
    intro h
    refine ih ?_
    simpa only [Multiset.forall_mem_cons, toldTrue_neg, toldTrue_conj, toldFalse_neg,
      toldFalse_disj, Bool.and_eq_true, and_assoc] using h
  | disjL _ _ ih₁ ih₂ | negConjL _ _ ih₁ ih₂ =>
    intro h
    simp only [Multiset.forall_mem_cons, toldTrue_neg, toldTrue_disj, toldFalse_conj,
      Bool.or_eq_true] at h
    rcases h with ⟨h | h, hΓ⟩
    · exact ih₁ (Multiset.forall_mem_cons.mpr ⟨h, hΓ⟩)
    · exact ih₂ (Multiset.forall_mem_cons.mpr ⟨h, hΓ⟩)
  | disjR _ ih | negNegR _ ih | negConjR _ ih =>
    intro h
    simpa only [exists_mem_cons_iff, toldTrue_neg, toldTrue_disj, toldFalse_neg,
      toldFalse_conj, Bool.or_eq_true, or_assoc] using ih h
  | conjR _ _ ih₁ ih₂ | negDisjR _ _ ih₁ ih₂ =>
    intro h
    simp only [exists_mem_cons_iff, toldTrue_neg, toldTrue_conj, toldFalse_disj, Bool.and_eq_true]
    rcases exists_mem_cons_iff.mp (ih₁ h) with h₁ | h₁
    · rcases exists_mem_cons_iff.mp (ih₂ h) with h₂ | h₂
      · exact .inl ⟨h₁, h₂⟩
      · exact .inr h₂
    · exact .inr h₁

/-! ### Completeness -/

/-- The number of steps that a formula can still be decomposed. Pushing a negation inwards makes it
smaller. -/
def weight : Formula Atom → ℕ
  | .atom _ => 1
  | ∼φ => weight φ + 1
  | φ ⋏ ψ => weight φ + weight ψ + 2
  | φ ⋎ ψ => weight φ + weight ψ + 2

/-- Atoms and negated atoms, the formulas to which no rule applies. -/
def IsLiteral : Formula Atom → Prop
  | .atom _ => True
  | ∼(.atom _) => True
  | _ => False

/-- An underivable sequent of literals has a countermodel. -/
theorem exists_not_holds_of_literals {Γ Δ : Multiset (Formula Atom)} (hΓ : ∀ φ ∈ Γ, IsLiteral φ)
    (hΔ : ∀ φ ∈ Δ, IsLiteral φ) (h : ¬ L.Derivable Γ Δ) :
    ∃ v : Atom → Four, L.Admits v ∧ ¬ Holds v Γ Δ := by
  classical
  have two {φ ψ : Formula Atom} (hne : φ ≠ ψ) {Θ : Multiset (Formula Atom)} (h₁ : φ ∈ Θ)
      (h₂ : ψ ∈ Θ) : ∃ Θ', Θ = φ ::ₘ ψ ::ₘ Θ' := by
    obtain ⟨Θ', rfl⟩ := Multiset.exists_cons_of_mem h₁
    obtain ⟨Θ'', rfl⟩ :=
      Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp h₂).resolve_left hne.symm)
    exact ⟨Θ'', rfl⟩
  have ne (a : Atom) : Formula.atom a ≠ ∼(.atom a) := nofun
  have hax : ∀ φ ∈ Γ, φ ∉ Δ := fun φ h₁ h₂ => by
    obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem h₁
    obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem h₂
    exact h (.ax φ Γ' Δ')
  have hglut : L.gluts = false → ∀ a, .atom a ∈ Γ → ∼(.atom a) ∉ Γ := fun hL a h₁ h₂ => by
    obtain ⟨Γ', rfl⟩ := two (ne a) h₁ h₂
    exact h (.noGlut hL _ Γ' Δ)
  have hgap : L.gaps = false → ∀ a, .atom a ∈ Δ → ∼(.atom a) ∉ Δ := fun hL a h₁ h₂ => by
    obtain ⟨Δ', rfl⟩ := two (ne a) h₁ h₂
    exact h (.noGap hL _ Γ Δ')
  have hmix : L.mixed = false → (∀ a, .atom a ∈ Γ → ∼(.atom a) ∉ Γ) ∨
      ∀ a, .atom a ∈ Δ → ∼(.atom a) ∉ Δ := fun hL => by
    by_contra! hno
    obtain ⟨⟨a, h₁, h₂⟩, c, h₃, h₄⟩ := hno
    obtain ⟨Γ', rfl⟩ := two (ne a) h₁ h₂
    obtain ⟨Δ', rfl⟩ := two (ne c) h₃ h₄
    exact h (.noMix hL _ _ Γ' Δ')
  -- First countermodel: `Γ` is told true and nothing else is. There may be gaps.
  let v₁ : Atom → Four := fun a => ⟨decide (.atom a ∈ Γ), decide (∼(.atom a) ∈ Γ)⟩
  -- Second countermodel: atoms on which `Γ` is silent get a classical value that suits `Δ`.
  let v₂ : Atom → Four := fun a =>
    ⟨decide (.atom a ∈ Γ ∨ ∼(.atom a) ∉ Γ ∧ .atom a ∉ Δ),
      decide (∼(.atom a) ∈ Γ ∨ .atom a ∉ Γ ∧ .atom a ∈ Δ)⟩
  have lit {φ : Formula Atom} (hφ : IsLiteral φ) :
      (∃ a, φ = .atom a) ∨ ∃ a, φ = ∼(.atom a) := by
    match φ, hφ with
    | .atom a, _ => exact .inl ⟨a, rfl⟩
    | ∼(.atom a), _ => exact .inr ⟨a, rfl⟩
  have not₁ : ¬ Holds v₁ Γ Δ := fun hv => by
    obtain ⟨φ, hφ, hT⟩ := hv fun φ hφ => by
      rcases lit (hΓ φ hφ) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simpa [v₁] using hφ
    rcases lit (hΔ φ hφ) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      exact hax _ (by simpa [v₁] using hT) hφ
  have not₂ (hΔ' : ∀ a, .atom a ∈ Δ → ∼(.atom a) ∉ Δ) : ¬ Holds v₂ Γ Δ := fun hv => by
    obtain ⟨φ, hφ, hT⟩ := hv fun φ hφ => by
      rcases lit (hΓ φ hφ) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [v₂, hφ]
    rcases lit (hΔ φ hφ) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp only [v₂, eval_atom, decide_eq_true_eq] at hT
      exact hT.elim (fun h => hax _ h hφ) fun h => h.2 hφ
    · simp only [v₂, eval_atom, toldTrue_neg, decide_eq_true_eq] at hT
      exact hT.elim (fun h => hax _ h hφ) fun h => hΔ' a h.2 hφ
  have hb (x : Four) : x ≠ b ↔ ¬ (x.toldTrue ∧ x.toldFalse) := by revert x; decide
  have hn (x : Four) : x ≠ n ↔ x.toldTrue ∨ x.toldFalse := by revert x; decide
  have noGlut₁ (h : ∀ a, .atom a ∈ Γ → ∼(.atom a) ∉ Γ) (a : Atom) : v₁ a ≠ b := by
    have := h a
    simp only [hb, v₁, decide_eq_true_eq]
    tauto
  have noGlut₂ (h : ∀ a, .atom a ∈ Γ → ∼(.atom a) ∉ Γ) (a : Atom) : v₂ a ≠ b := by
    have := h a
    simp only [hb, v₂, decide_eq_true_eq]
    tauto
  have noGap₂ (a : Atom) : v₂ a ≠ n := by
    simp only [hn, v₂, decide_eq_true_eq]
    tauto
  by_cases hL : L.gaps = false
  · exact ⟨v₂, ⟨fun h => noGlut₂ (hglut h), fun _ => noGap₂, fun _ => .inr noGap₂⟩,
      not₂ (hgap hL)⟩
  · by_cases hmixed : L.mixed = false
    · rcases hmix hmixed with h' | h'
      · exact ⟨v₁, ⟨fun _ => noGlut₁ h', fun h => absurd h hL, fun _ => .inl (noGlut₁ h')⟩, not₁⟩
      · exact ⟨v₂, ⟨fun h => noGlut₂ (hglut h), fun _ => noGap₂, fun _ => .inr noGap₂⟩, not₂ h'⟩
    · exact ⟨v₁, ⟨fun h => noGlut₁ (hglut h), fun h => absurd h hL, fun h => absurd h hmixed⟩,
        not₁⟩

/-- A sequent that holds at every valuation of the system is derivable. -/
theorem derivable_of_holds {Γ Δ : Multiset (Formula Atom)}
    (h : ∀ v, L.Admits v → Holds v Γ Δ) : L.Derivable Γ Δ := by
  -- Induction on the total weight. Every rule can be read backwards without losing validity.
  induction hN : (Γ.map weight).sum + (Δ.map weight).sum using Nat.strong_induction_on
    generalizing Γ Δ with
  | _ N ih =>
  subst hN
  by_cases hΓ : ∀ φ ∈ Γ, IsLiteral φ
  · by_cases hΔ : ∀ φ ∈ Δ, IsLiteral φ
    · by_contra hno
      obtain ⟨v, hv, hnot⟩ := exists_not_holds_of_literals hΓ hΔ hno
      exact hnot (h v hv)
    · push Not at hΔ
      obtain ⟨χ, hχ, hlit⟩ := hΔ
      obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem hχ
      have back {Γ' Δ' : Multiset (Formula Atom)}
          (hw : (Γ'.map weight).sum + (Δ'.map weight).sum <
            (Γ.map weight).sum + ((χ ::ₘ Δ).map weight).sum)
          (h' : ∀ v, Holds v Γ (χ ::ₘ Δ) → Holds v Γ' Δ') : L.Derivable Γ' Δ' :=
        ih _ hw (fun v hv => h' v (h v hv)) rfl
      clear ih h hΓ hχ
      match χ, hlit with
      | φ ⋏ ψ, _ =>
        apply Derivable.conjR <;> apply back <;>
          simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, exists_mem_cons_iff,
            toldTrue_conj, Bool.and_eq_true] <;> first | omega | tauto
      | φ ⋎ ψ, _ =>
        apply Derivable.disjR; apply back <;>
          simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, exists_mem_cons_iff,
            toldTrue_disj, Bool.or_eq_true] <;> first | omega | tauto
      | ∼∼φ, _ =>
        apply Derivable.negNegR; apply back <;>
          simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, exists_mem_cons_iff,
            toldTrue_neg, toldFalse_neg] <;> first | omega | tauto
      | ∼(φ ⋏ ψ), _ =>
        apply Derivable.negConjR; apply back <;>
          simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, exists_mem_cons_iff,
            toldTrue_neg, toldFalse_conj, Bool.or_eq_true] <;> first | omega | tauto
      | ∼(φ ⋎ ψ), _ =>
        apply Derivable.negDisjR <;> apply back <;>
          simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, exists_mem_cons_iff,
            toldTrue_neg, toldFalse_disj, Bool.and_eq_true] <;> first | omega | tauto
      | .atom _, hlit => exact absurd trivial hlit
      | ∼(.atom _), hlit => exact absurd trivial hlit
  · push Not at hΓ
    obtain ⟨χ, hχ, hlit⟩ := hΓ
    obtain ⟨Γ, rfl⟩ := Multiset.exists_cons_of_mem hχ
    have back {Γ' Δ' : Multiset (Formula Atom)}
        (hw : (Γ'.map weight).sum + (Δ'.map weight).sum <
          ((χ ::ₘ Γ).map weight).sum + (Δ.map weight).sum)
        (h' : ∀ v, Holds v (χ ::ₘ Γ) Δ → Holds v Γ' Δ') : L.Derivable Γ' Δ' :=
      ih _ hw (fun v hv => h' v (h v hv)) rfl
    clear ih h hχ
    match χ, hlit with
    | φ ⋏ ψ, _ =>
      apply Derivable.conjL; apply back <;>
        simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, Multiset.forall_mem_cons,
          toldTrue_conj, Bool.and_eq_true] <;> first | omega | tauto
    | φ ⋎ ψ, _ =>
      apply Derivable.disjL <;> apply back <;>
        simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, Multiset.forall_mem_cons,
          toldTrue_disj, Bool.or_eq_true] <;> first | omega | tauto
    | ∼∼φ, _ =>
      apply Derivable.negNegL; apply back <;>
        simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, Multiset.forall_mem_cons,
          toldTrue_neg, toldFalse_neg] <;> first | omega | tauto
    | ∼(φ ⋏ ψ), _ =>
      apply Derivable.negConjL <;> apply back <;>
        simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, Multiset.forall_mem_cons,
          toldTrue_neg, toldFalse_conj, Bool.or_eq_true] <;> first | omega | tauto
    | ∼(φ ⋎ ψ), _ =>
      apply Derivable.negDisjL; apply back <;>
        simp only [Holds, Multiset.map_cons, Multiset.sum_cons, weight, Multiset.forall_mem_cons,
          toldTrue_neg, toldFalse_disj, Bool.and_eq_true] <;> first | omega | tauto
    | .atom _, hlit => exact absurd trivial hlit
    | ∼(.atom _), hlit => exact absurd trivial hlit

/-- Soundness and completeness: a sequent is derivable in the calculus for `L` iff each valuation of
`L` that tells all of `Γ` true tells some member of `Δ` true. -/
theorem derivable_iff {Γ Δ : Multiset (Formula Atom)} :
    L.Derivable Γ Δ ↔ L.EntailsSome {φ | φ ∈ Γ} {φ | φ ∈ Δ} :=
  ⟨fun h _ hv => h.holds hv, derivable_of_holds⟩

/-- For a single premise and a single conclusion. -/
theorem derivable_singleton_iff {φ ψ : Formula Atom} :
    L.Derivable {φ} {ψ} ↔ L.Entails {φ} ψ := by
  rw [derivable_iff, ← entailsSome_singleton]; simp

/-! ### Admissible rules -/

/-- Weakening and contraction are admissible: only membership matters. -/
theorem Derivable.mono {Γ Γ' Δ Δ' : Multiset (Formula Atom)} (h : L.Derivable Γ Δ)
    (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') : L.Derivable Γ' Δ' :=
  derivable_of_holds fun _ hv h' =>
    have ⟨ψ, hψ, hT⟩ := h.holds hv fun φ hφ => h' φ (hΓ hφ)
    ⟨ψ, hΔ hψ, hT⟩

/-- Cut is admissible. -/
theorem Derivable.cut {Γ Δ : Multiset (Formula Atom)} {φ : Formula Atom}
    (h₁ : L.Derivable Γ (φ ::ₘ Δ)) (h₂ : L.Derivable (φ ::ₘ Γ) Δ) : L.Derivable Γ Δ :=
  derivable_of_holds fun _ hv hΓ => by
    obtain ⟨ψ, hψ, hT⟩ := h₁.holds hv hΓ
    rcases Multiset.mem_cons.mp hψ with rfl | hψ
    · exact h₂.holds hv (Multiset.forall_mem_cons.mpr ⟨hT, hΓ⟩)
    · exact ⟨ψ, hψ, hT⟩

/-- Truth tables decide derivability. -/
instance [Fintype Atom] [DecidableEq Atom] (L : System) (Γ Δ : Multiset (Formula Atom)) :
    Decidable (L.Derivable Γ Δ) :=
  have (v : Atom → Four) : Decidable (∀ φ ∈ Γ, (φ.eval v).toldTrue) :=
    Multiset.decidableForallMultiset
  have (v : Atom → Four) : Decidable (∃ ψ ∈ Δ, (ψ.eval v).toldTrue) :=
    Multiset.decidableExistsMultiset
  decidable_of_iff (∀ v : Atom → Four, L.Admits v →
    (∀ φ ∈ Γ, (φ.eval v).toldTrue) → ∃ ψ ∈ Δ, (ψ.eval v).toldTrue) derivable_iff.symm

/-! ### Compactness and strong completeness -/

/-- Strong completeness: `Γ` entails some member of `Δ` or other iff a sequent between finite parts
of `Γ` and `Δ` is derivable. The proof uses the compactness of the space of valuations. -/
theorem entailsSome_iff_exists_derivable {Γ Δ : Set (Formula Atom)} :
    L.EntailsSome Γ Δ ↔ ∃ Γ₀ Δ₀ : Multiset (Formula Atom),
      (∀ φ ∈ Γ₀, φ ∈ Γ) ∧ (∀ ψ ∈ Δ₀, ψ ∈ Δ) ∧ L.Derivable Γ₀ Δ₀ := by
  classical
  constructor
  · intro h
    let : TopologicalSpace Four := ⊥
    have : DiscreteTopology Four := ⟨rfl⟩
    have cont (φ : Formula Atom) : Continuous fun v : Atom → Four => φ.eval v := by
      have op₂ (g : Four → Four → Four) {g₁ g₂ : (Atom → Four) → Four} (h₁ : Continuous g₁)
          (h₂ : Continuous g₂) : Continuous fun v => g (g₁ v) (g₂ v) :=
        (continuous_of_discreteTopology (f := fun p : Four × Four => g p.1 p.2)).comp
          (h₁.prodMk h₂)
      induction φ with
      | atom a => exact continuous_apply a
      | neg _ ih => exact (continuous_of_discreteTopology (f := fun x : Four => xᶜ)).comp ih
      | conj _ _ ih₁ ih₂ => exact op₂ (· ⊓ ·) ih₁ ih₂
      | disj _ _ ih₁ ih₂ => exact op₂ (· ⊔ ·) ih₁ ih₂
    have closed (φ : Formula Atom) (x : Bool) :
        IsClosed {v : Atom → Four | (φ.eval v).toldTrue = x} :=
      (isClosed_discrete {y : Four | y.toldTrue = x}).preimage (cont φ)
    have avoid (x : Four) : IsClosed {v : Atom → Four | ∀ a, v a ≠ x} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a =>
        (isClosed_discrete {y : Four | y ≠ x}).preimage (continuous_apply (A := fun _ => Four) a)
    have admits : IsClosed {v : Atom → Four | L.Admits v} := by
      have imp (p : Prop) {s : Set (Atom → Four)} (hs : IsClosed s) :
          IsClosed {v | p → v ∈ s} := by by_cases hp : p <;> simp [hp, hs]
      exact (imp _ (avoid b)).inter ((imp _ (avoid n)).inter (imp _ ((avoid b).union (avoid n))))
    by_contra! hno
    obtain ⟨v, hv, hΓΔ⟩ := admits.isCompact.inter_iInter_nonempty
      (fun p : Γ ⊕ Δ => p.elim (fun φ => {v : Atom → Four | (φ.1.eval v).toldTrue = true})
        fun ψ => {v : Atom → Four | (ψ.1.eval v).toldTrue = false})
      (by rintro (φ | ψ) <;> exact closed _ _) fun s => by
        have hs := hno (s.toLeft.val.map (·.1)) (s.toRight.val.map (·.1))
          (by simp only [Multiset.mem_map]; rintro _ ⟨φ, _, rfl⟩; exact φ.2)
          (by simp only [Multiset.mem_map]; rintro _ ⟨ψ, _, rfl⟩; exact ψ.2)
        simp only [derivable_iff, EntailsSome, not_forall] at hs
        obtain ⟨v, hv, h₁, h₂⟩ := hs
        refine ⟨v, hv, Set.mem_iInter₂.mpr ?_⟩
        rintro (φ | ψ) hp
        · exact h₁ φ.1 (Multiset.mem_map.mpr ⟨φ, by simpa using hp, rfl⟩)
        · refine Bool.eq_false_iff.mpr fun hT => h₂ ⟨ψ.1, ?_, hT⟩
          exact Multiset.mem_map.mpr ⟨ψ, by simpa using hp, rfl⟩
    have hΓΔ := Set.mem_iInter.mp hΓΔ
    obtain ⟨ψ, hψ, hT⟩ := h v hv fun φ hφ => hΓΔ (.inl ⟨φ, hφ⟩)
    exact Bool.eq_false_iff.mp (hΓΔ (.inr ⟨ψ, hψ⟩)) hT
  · rintro ⟨Γ₀, Δ₀, hΓ, hΔ, hd⟩ v hv h
    obtain ⟨ψ, hψ, hT⟩ := hd.holds hv fun φ hφ => h φ (hΓ φ hφ)
    exact ⟨ψ, hΔ ψ hψ, hT⟩

/-! ### Soundness of FDE for De Morgan algebras -/

/-- If a sequent is derivable in `FDE`, then in every De Morgan algebra the meet of the premises
lies below the join of the conclusions. -/
theorem fde_derivable_le {Γ Δ : Multiset (Formula Atom)} (h : FDE.Derivable Γ Δ) {α : Type v}
    [DeMorganAlgebra α] (v : Atom → α) :
    (Γ.map (Formula.eval v)).inf ≤ (Δ.map (Formula.eval v)).sup := by
  induction h with
  | noGlut hL | noGap hL | noMix hL => exact absurd hL (by decide)
  | ax φ =>
    simp only [Multiset.map_cons, Multiset.inf_cons, Multiset.sup_cons]
    exact inf_le_left.trans le_sup_left
  | conjL _ ih | negNegL _ ih | disjR _ ih | negNegR _ ih | negConjR _ ih | negDisjL _ ih =>
    simpa only [Multiset.map_cons, Multiset.inf_cons, Multiset.sup_cons, Formula.eval, inf_assoc,
      sup_assoc, DeMorganAlgebra.compl_compl, DeMorganAlgebra.compl_inf,
      DeMorganAlgebra.compl_sup] using ih
  | disjL _ _ ih₁ ih₂ | negConjL _ _ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.inf_cons, Formula.eval,
      DeMorganAlgebra.compl_inf, inf_sup_right] at *
    exact sup_le ih₁ ih₂
  | conjR _ _ ih₁ ih₂ | negDisjR _ _ ih₁ ih₂ =>
    simp only [Multiset.map_cons, Multiset.sup_cons, Formula.eval,
      DeMorganAlgebra.compl_sup, sup_inf_right] at *
    exact le_inf ih₁ ih₂

/-- An entailment of `FDE` holds as an inequality in every De Morgan algebra. -/
theorem Entails.eval_le {φ ψ : Formula Atom} (h : FDE.Entails {φ} ψ) {α : Type v}
    [DeMorganAlgebra α] (v : Atom → α) : φ.eval v ≤ ψ.eval v := by
  simpa using fde_derivable_le (derivable_singleton_iff.mpr h) v

/-- `φ` entails `ψ` in `FDE` iff `φ ≤ ψ` holds in every De Morgan algebra. -/
theorem fde_entails_iff_forall_deMorgan {φ ψ : Formula Atom} : FDE.Entails {φ} ψ ↔
    ∀ (α : Type) [DeMorganAlgebra α] (v : Atom → α), φ.eval v ≤ ψ.eval v :=
  ⟨fun h _ _ v => h.eval_le v, fun h => fde_entails_iff_le.mpr (h Four)⟩

end System

end ParaconsistentLogic
