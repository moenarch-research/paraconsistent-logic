/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ParaconsistentLogic.Semantics
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Fin.Basic

/-!
# Three values, and the common part of LP and K₃

`LP` and `K3` are usually given by the same three-valued tables, with minimum for conjunction,
maximum for disjunction and reversal for negation. They differ in what counts as holding: only the
greatest value in `K3`, and every value but the least in `LP`. This file proves that these
definitions agree with the ones by gluts and gaps.

First-degree entailment is contained in the common part of `K3` and `LP`, but it is not equal to
it: `p ⋏ ∼p` entails `q ⋎ ∼q` in both logics and not in `FDE`. The common part is the logic
`RMfde`. It is the logic of the order of the three values.

## Main results

* `System.k3_entails_iff_three`, `System.lp_entails_iff_three`
* `System.rmfde_entails_iff_le`: `φ` entails `ψ` in both `K3` and `LP` iff the value of `φ` is at
  most that of `ψ` under each three-valued valuation.
* `System.rmfde_entails_mingle`, `System.not_fde_entails_mingle`: the common part of `K3` and `LP`
  is more than `FDE`.
-/

@[expose] public section

namespace ParaconsistentLogic

universe u

variable {Atom : Type u}

open Formula Four

/-- The three-valued tables of strong Kleene logic and of `LP`: 0 is false, 2 is true, and 1 lies
between them. -/
def Formula.evalThree (v : Atom → Fin 3) : Formula Atom → Fin 3
  | atom a => v a
  | ∼φ => (φ.evalThree v).rev
  | φ ⋏ ψ => min (φ.evalThree v) (ψ.evalThree v)
  | φ ⋎ ψ => max (φ.evalThree v) (ψ.evalThree v)

/-- The three values as four values, with a gap in the middle. -/
def Four.ofThreeGap : Fin 3 → Four := ![f, n, t]

/-- The three values as four values, with a glut in the middle. -/
def Four.ofThreeGlut : Fin 3 → Four := ![f, b, t]

/-- With the middle value read as a gap, the three-valued tables give the same values as the
four-valued ones. -/
theorem eval_ofThreeGap (v : Atom → Fin 3) (φ : Formula Atom) :
    φ.eval (fun a => ofThreeGap (v a)) = ofThreeGap (φ.evalThree v) := by
  have op : ∀ x y, (ofThreeGap x)ᶜ = ofThreeGap x.rev ∧
      ofThreeGap x ⊓ ofThreeGap y = ofThreeGap (min x y) ∧
      ofThreeGap x ⊔ ofThreeGap y = ofThreeGap (max x y) := by decide
  induction φ with
  | atom a => rfl
  | neg _ ih => simp only [Formula.eval, evalThree, ih, (op _ 0).1]
  | conj _ _ ih₁ ih₂ => simp only [Formula.eval, evalThree, ih₁, ih₂, (op _ _).2.1]
  | disj _ _ ih₁ ih₂ => simp only [Formula.eval, evalThree, ih₁, ih₂, (op _ _).2.2]

/-- With the middle value read as a glut, the three-valued tables give the same values as the
four-valued ones. -/
theorem eval_ofThreeGlut (v : Atom → Fin 3) (φ : Formula Atom) :
    φ.eval (fun a => ofThreeGlut (v a)) = ofThreeGlut (φ.evalThree v) := by
  have op : ∀ x y, (ofThreeGlut x)ᶜ = ofThreeGlut x.rev ∧
      ofThreeGlut x ⊓ ofThreeGlut y = ofThreeGlut (min x y) ∧
      ofThreeGlut x ⊔ ofThreeGlut y = ofThreeGlut (max x y) := by decide
  induction φ with
  | atom a => rfl
  | neg _ ih => simp only [Formula.eval, evalThree, ih, (op _ 0).1]
  | conj _ _ ih₁ ih₂ => simp only [Formula.eval, evalThree, ih₁, ih₂, (op _ _).2.1]
  | disj _ _ ih₁ ih₂ => simp only [Formula.eval, evalThree, ih₁, ih₂, (op _ _).2.2]

namespace System

/-- The valuations of K3 are the three-valued ones with the middle value read as a gap. -/
theorem admits_k3_iff_three {v : Atom → Four} :
    K3.Admits v ↔ ∃ w : Atom → Fin 3, v = fun a => ofThreeGap (w a) := by
  have h : ∀ x, x ≠ b → ∃ y, ofThreeGap y = x := by decide
  rw [admits_k3]
  constructor
  · intro hv
    choose w hw using fun a => h _ (hv a)
    exact ⟨w, funext fun a => (hw a).symm⟩
  · rintro ⟨w, rfl⟩ a
    exact (by decide : ∀ y, ofThreeGap y ≠ b) _

/-- The valuations of LP are the three-valued ones with the middle value read as a glut. -/
theorem admits_lp_iff_three {v : Atom → Four} :
    LP.Admits v ↔ ∃ w : Atom → Fin 3, v = fun a => ofThreeGlut (w a) := by
  have h : ∀ x, x ≠ n → ∃ y, ofThreeGlut y = x := by decide
  rw [admits_lp]
  constructor
  · intro hv
    choose w hw using fun a => h _ (hv a)
    exact ⟨w, funext fun a => (hw a).symm⟩
  · rintro ⟨w, rfl⟩ a
    exact (by decide : ∀ y, ofThreeGlut y ≠ n) _

variable {Γ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-- `K3` by three-valued tables: only the greatest value is designated. -/
theorem k3_entails_iff_three : K3.Entails Γ φ ↔
    ∀ v : Atom → Fin 3, (∀ ψ ∈ Γ, ψ.evalThree v = 2) → φ.evalThree v = 2 := by
  have h : ∀ x, (ofThreeGap x).toldTrue = true ↔ x = 2 := by decide
  simp only [Entails, admits_k3_iff_three, forall_exists_index, forall_eq_apply_imp_iff,
    eval_ofThreeGap, h]

/-- `LP` by three-valued tables, as in Priest's paper: every value but the least is designated. -/
theorem lp_entails_iff_three : LP.Entails Γ φ ↔
    ∀ v : Atom → Fin 3, (∀ ψ ∈ Γ, ψ.evalThree v ≠ 0) → φ.evalThree v ≠ 0 := by
  have h : ∀ x, (ofThreeGlut x).toldTrue = true ↔ x ≠ 0 := by decide
  simp only [Entails, admits_lp_iff_three, forall_exists_index, forall_eq_apply_imp_iff,
    eval_ofThreeGlut, h]

/-- The common part of `K3` and `LP` is the logic of the order of the three values. -/
theorem rmfde_entails_iff_le : RMfde.Entails {φ} ψ ↔
    ∀ v : Atom → Fin 3, φ.evalThree v ≤ ψ.evalThree v := by
  have h : ∀ x y : Fin 3, (x = 2 → y = 2) ∧ (x ≠ 0 → y ≠ 0) ↔ x ≤ y := by decide
  simp only [rmfde_entails_iff, k3_entails_iff_three, lp_entails_iff_three, Set.mem_singleton_iff,
    forall_eq, ← forall_and, h]

/-- In both `K3` and `LP` a contradiction entails every instance of excluded middle. -/
theorem rmfde_entails_mingle (φ ψ : Formula Atom) : RMfde.Entails {φ ⋏ ∼φ} (ψ ⋎ ∼ψ) := by
  have h : ∀ x y : Fin 3, min x x.rev ≤ max y y.rev := by decide
  exact rmfde_entails_iff_le.mpr fun v => h _ _

/-- This is not so in `FDE`, which is therefore less than the common part of `K3` and `LP`. -/
theorem not_fde_entails_mingle {p q : Atom} (hpq : p ≠ q) :
    ¬ FDE.Entails {.atom p ⋏ ∼(.atom p)} (.atom q ⋎ ∼(.atom q)) := by
  classical
  intro h
  have := h (fun a => if a = p then b else n) (admits_fde _) (by
    rintro _ rfl
    simp only [toldTrue_conj, toldTrue_neg, eval_atom, ite_true, Bool.and_self])
  simp only [toldTrue_disj, toldTrue_neg, eval_atom, hpq.symm, ite_false, Bool.or_self] at this
  exact absurd this (by decide)

end System

end ParaconsistentLogic
