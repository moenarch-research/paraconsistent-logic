/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic

/-!
# De Morgan algebras and the four truth values

A De Morgan algebra is a bounded distributive lattice with an order-reversing involution. A
Boolean algebra is a De Morgan algebra, but in general `x ⊓ xᶜ = ⊥` and `x ⊔ xᶜ = ⊤` can fail. The
four truth values of N. Belnap, *A useful four-valued logic* (1977), are the example that matters
here: a sentence can be told true, told false, both, or neither. The values are therefore pairs of
Booleans.

## Main definitions

* `ParaconsistentLogic.DeMorganAlgebra`
* `ParaconsistentLogic.Four`: the four values with the order of truth.
* `ParaconsistentLogic.Four.InfoLE`: the order of information.
-/

@[expose] public section

namespace ParaconsistentLogic

universe u

/-- A De Morgan algebra: a bounded distributive lattice with an order-reversing involution. -/
class DeMorganAlgebra (α : Type u) extends DistribLattice α, BoundedOrder α, Compl α where
  /-- Double complements cancel. -/
  protected compl_compl (x : α) : xᶜᶜ = x
  /-- Taking complements reverses the order. -/
  protected compl_le_compl {x y : α} : x ≤ y → yᶜ ≤ xᶜ

/-- A Boolean algebra is a De Morgan algebra. -/
instance (priority := 100) BooleanAlgebra.toDeMorganAlgebra (α : Type u) [BooleanAlgebra α] :
    DeMorganAlgebra α where
  compl_compl := compl_compl
  compl_le_compl := compl_le_compl

namespace DeMorganAlgebra

variable {α : Type u} [DeMorganAlgebra α] (x y : α)

protected theorem compl_le_iff {x y : α} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  constructor <;> intro h <;>
    simpa only [DeMorganAlgebra.compl_compl] using DeMorganAlgebra.compl_le_compl h

protected theorem le_compl_iff {x y : α} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  constructor <;> intro h <;>
    simpa only [DeMorganAlgebra.compl_compl] using DeMorganAlgebra.compl_le_compl h

/-- De Morgan's law for joins. -/
protected theorem compl_sup : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ :=
  le_antisymm
    (le_inf (DeMorganAlgebra.compl_le_compl le_sup_left)
      (DeMorganAlgebra.compl_le_compl le_sup_right))
    (DeMorganAlgebra.le_compl_iff.mpr (sup_le (DeMorganAlgebra.le_compl_iff.mpr inf_le_left)
      (DeMorganAlgebra.le_compl_iff.mpr inf_le_right)))

/-- De Morgan's law for meets. -/
protected theorem compl_inf : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  rw [← DeMorganAlgebra.compl_compl (xᶜ ⊔ yᶜ), DeMorganAlgebra.compl_sup,
    DeMorganAlgebra.compl_compl, DeMorganAlgebra.compl_compl]

end DeMorganAlgebra

/-- The four truth values of Belnap and Dunn. A value records whether a sentence is told true and
whether it is told false. The two records are independent of each other. -/
@[ext]
structure Four where
  /-- Whether the sentence is told true. -/
  toldTrue : Bool
  /-- Whether the sentence is told false. -/
  toldFalse : Bool
  deriving DecidableEq, Repr

namespace Four

/-- Told true only. -/
abbrev t : Four := ⟨true, false⟩
/-- Told false only. -/
abbrev f : Four := ⟨false, true⟩
/-- A glut: told both true and false. -/
abbrev b : Four := ⟨true, true⟩
/-- A gap: told neither true nor false. -/
abbrev n : Four := ⟨false, false⟩

instance : Fintype Four := ⟨{t, f, b, n}, by rintro ⟨_ | _, _ | _⟩ <;> decide⟩

/-- The order of truth: `x ≤ y` if `y` is told true whenever `x` is, and `x` is told false whenever
`y` is. So `f` is least, `t` is greatest, and `b` and `n` are incomparable. -/
instance : LE Four := ⟨fun x y => (x.toldTrue → y.toldTrue) ∧ (y.toldFalse → x.toldFalse)⟩

/-- In the order of truth `x` lies below `y` iff `y` is told true whenever `x` is, and `x` is told
false whenever `y` is. -/
theorem le_def {x y : Four} :
    x ≤ y ↔ (x.toldTrue → y.toldTrue) ∧ (y.toldFalse → x.toldFalse) := Iff.rfl

instance : DecidableLE Four := fun _ _ => decidable_of_iff _ le_def.symm

/-- Negation exchanges truth and falsity. A conjunction is told true if both parts are, and told
false if one of them is. A disjunction is told true if one part is, and told false if both are. -/
instance : DeMorganAlgebra Four where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf x y := ⟨x.toldTrue && y.toldTrue, x.toldFalse || y.toldFalse⟩
  sup x y := ⟨x.toldTrue || y.toldTrue, x.toldFalse && y.toldFalse⟩
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  le_sup_inf := by decide
  top := t
  bot := f
  le_top := by decide
  bot_le := by decide
  compl x := ⟨x.toldFalse, x.toldTrue⟩
  compl_compl _ := rfl
  compl_le_compl := by decide

/-- The order of truth is the product of two two-element chains, one of them reversed. -/
def orderIso : Four ≃o Bool × Boolᵒᵈ where
  toFun x := (x.toldTrue, .toDual x.toldFalse)
  invFun p := ⟨p.1, p.2.ofDual⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by decide

/-- The order of information: `y` is told everything that `x` is told. Here `n` is least, `b` is
greatest, and `t` and `f` are incomparable. -/
def InfoLE (x y : Four) : Prop :=
  (x.toldTrue → y.toldTrue) ∧ (x.toldFalse → y.toldFalse)

instance : DecidableRel InfoLE := fun x y =>
  inferInstanceAs (Decidable ((x.toldTrue → y.toldTrue) ∧ (x.toldFalse → y.toldFalse)))

/-- Conflation exchanges gluts and gaps and leaves `t` and `f` alone. -/
def conflation (x : Four) : Four := ⟨!x.toldFalse, !x.toldTrue⟩

end Four

end ParaconsistentLogic
