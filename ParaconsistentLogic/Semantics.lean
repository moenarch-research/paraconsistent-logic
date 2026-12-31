/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ParaconsistentLogic.DeMorgan
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Insert

/-!
# Five logics of truth and falsity

A valuation gives each atom one of the four values, and the connectives work as in the algebra of
these values. A conclusion follows from premises if it is told true whenever they are. What counts
as a valuation makes the difference between the logics:

| system | gluts | gaps | |
| --- | --- | --- | --- |
| `FDE` | yes | yes | first-degree entailment (Belnap, Dunn) |
| `RMfde` | yes | yes, but not both in one valuation | the common part of `LP` and `K3` |
| `LP` | yes | no | the logic of paradox (Priest) |
| `K3` | no | yes | strong Kleene logic |
| `CL` | no | no | classical logic |

`LP` is usually given by three-valued tables. `ParaconsistentLogic.ThreeValued` proves that this is
the same logic.

J. M. Dunn, *Intuitive semantics for first-degree entailments and "coupled trees"* (1976), uses a
relation between sentences and the two classical values in place of a function into four values.
`entails_iff_relational` proves that this makes no difference.

Implication is not a primitive. `φ ⇒ ψ` is the material conditional `∼φ ⋎ ψ`.

## Main results

* `eval_infoLE`: more information about the atoms gives more information about every formula.
* `System.Entails.anti`: a system with fewer valuations has more consequences.
* `System.fde_entails_iff_le`: in `FDE`, `φ` entails `ψ` iff the value of `φ` is below that of `ψ`.
* `System.entails_neg_iff`: contraposition exchanges `LP` and `K3`.
* `System.entails_iff_relational`: Dunn's relational semantics agrees with the functional one.
-/

@[expose] public section

namespace ParaconsistentLogic

universe u v

/-- Formulas built from atoms with negation, conjunction and disjunction. -/
inductive Formula (Atom : Type u) : Type u where
  /-- An atomic formula. -/
  | atom (a : Atom) : Formula Atom
  /-- Negation. -/
  | neg (φ : Formula Atom) : Formula Atom
  /-- Conjunction. -/
  | conj (φ ψ : Formula Atom) : Formula Atom
  /-- Disjunction. -/
  | disj (φ ψ : Formula Atom) : Formula Atom
  deriving DecidableEq, Repr

@[inherit_doc] scoped prefix:75 "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.conj
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.disj

variable {Atom : Type u}

namespace Formula

/-- The material conditional `∼φ ⋎ ψ`. -/
def material (φ ψ : Formula Atom) : Formula Atom := ∼φ ⋎ ψ

/-- The atoms that occur in a formula. -/
def atoms : Formula Atom → Set Atom
  | atom a => {a}
  | ∼φ => φ.atoms
  | φ ⋏ ψ => φ.atoms ∪ ψ.atoms
  | φ ⋎ ψ => φ.atoms ∪ ψ.atoms

/-- The value of a formula in a De Morgan algebra. -/
def eval {α : Type v} [DeMorganAlgebra α] (v : Atom → α) : Formula Atom → α
  | atom a => v a
  | ∼φ => (φ.eval v)ᶜ
  | φ ⋏ ψ => φ.eval v ⊓ ψ.eval v
  | φ ⋎ ψ => φ.eval v ⊔ ψ.eval v

/-- The value of a formula depends only on the atoms that occur in it. -/
theorem eval_congr {α : Type v} [DeMorganAlgebra α] {v w : Atom → α} {φ : Formula Atom}
    (h : ∀ a ∈ φ.atoms, v a = w a) : φ.eval v = φ.eval w := by
  induction φ with
  | atom a => exact h a rfl
  | neg _ ih => exact congrArg _ (ih h)
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
    simp only [eval, ih₁ fun a ha => h a (.inl ha), ih₂ fun a ha => h a (.inr ha)]

end Formula

@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.material

open Formula Four

section Told

variable (v : Atom → Four) (φ ψ : Formula Atom)

@[simp] theorem eval_atom {α : Type v} [DeMorganAlgebra α] (v : Atom → α) (a : Atom) :
    (Formula.atom a).eval v = v a := rfl

@[simp] theorem toldTrue_neg : ((∼φ).eval v).toldTrue = (φ.eval v).toldFalse := rfl

@[simp] theorem toldFalse_neg : ((∼φ).eval v).toldFalse = (φ.eval v).toldTrue := rfl

@[simp] theorem toldTrue_conj : ((φ ⋏ ψ).eval v).toldTrue =
    ((φ.eval v).toldTrue && (ψ.eval v).toldTrue) := rfl

@[simp] theorem toldFalse_conj : ((φ ⋏ ψ).eval v).toldFalse =
    ((φ.eval v).toldFalse || (ψ.eval v).toldFalse) := rfl

@[simp] theorem toldTrue_disj : ((φ ⋎ ψ).eval v).toldTrue =
    ((φ.eval v).toldTrue || (ψ.eval v).toldTrue) := rfl

@[simp] theorem toldFalse_disj : ((φ ⋎ ψ).eval v).toldFalse =
    ((φ.eval v).toldFalse && (ψ.eval v).toldFalse) := rfl

@[simp] theorem toldTrue_material : ((φ ⇒ ψ).eval v).toldTrue =
    ((φ.eval v).toldFalse || (ψ.eval v).toldTrue) := rfl

end Told

/-- More information about the atoms gives more information about every formula. -/
theorem eval_infoLE {v w : Atom → Four} (h : ∀ a, (v a).InfoLE (w a)) (φ : Formula Atom) :
    (φ.eval v).InfoLE (φ.eval w) := by
  induction φ with
  | atom a => exact h a
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ =>
    simp only [InfoLE, toldTrue_conj, toldFalse_conj, toldTrue_disj, toldFalse_disj,
      Bool.and_eq_true, Bool.or_eq_true] at *
    tauto

/-- Conflation commutes with all connectives. -/
theorem eval_conflation (v : Atom → Four) (φ : Formula Atom) :
    φ.eval (fun a => (v a).conflation) = (φ.eval v).conflation := by
  induction φ with
  | atom a => rfl
  | neg _ ih => simp only [Formula.eval, ih]; rfl
  | conj _ _ ih₁ ih₂ =>
    simp only [Formula.eval, ih₁, ih₂]
    ext <;> simp only [conflation, Min.min, SemilatticeInf.inf, Lattice.inf, Bool.not_or,
      Bool.not_and]
  | disj _ _ ih₁ ih₂ =>
    simp only [Formula.eval, ih₁, ih₂]
    ext <;> simp only [conflation, Max.max, SemilatticeSup.sup, Bool.not_or, Bool.not_and]

/-! ### Systems -/

/-- Which valuations a logic admits. -/
@[ext]
structure System where
  /-- Whether atoms may be both true and false. -/
  gluts : Bool
  /-- Whether atoms may be neither true nor false. -/
  gaps : Bool
  /-- Whether one valuation may have both gluts and gaps. This matters only if both are allowed. -/
  mixed : Bool
  deriving DecidableEq, Repr

namespace System

/-- First-degree entailment: all valuations. -/
def FDE : System := ⟨true, true, true⟩

/-- Valuations with gluts and valuations with gaps, but none with both. In the literature this logic
is known as the first-degree fragment of the logic R-mingle, and hence the name. This is not proved
here, because the language has no implication of R-mingle. -/
def RMfde : System := ⟨true, true, false⟩

/-- Priest's logic of paradox: no gaps. -/
def LP : System := ⟨true, false, true⟩

/-- Strong Kleene logic: no gluts. -/
def K3 : System := ⟨false, true, true⟩

/-- Classical logic: neither gluts nor gaps. -/
def CL : System := ⟨false, false, true⟩

variable (L : System)

/-- `L.Admits v`: the valuation `v` belongs to the logic `L`. -/
def Admits (v : Atom → Four) : Prop :=
  (L.gluts = false → ∀ a, v a ≠ b) ∧ (L.gaps = false → ∀ a, v a ≠ n) ∧
    (L.mixed = false → (∀ a, v a ≠ b) ∨ ∀ a, v a ≠ n)

/-- `L.EntailsSome Γ Δ`: whenever all of `Γ` is told true, some member of `Δ` is told true. -/
def EntailsSome (Γ Δ : Set (Formula Atom)) : Prop :=
  ∀ v : Atom → Four, L.Admits v → (∀ φ ∈ Γ, (φ.eval v).toldTrue) → ∃ ψ ∈ Δ, (ψ.eval v).toldTrue

/-- `L.Entails Γ φ`: whenever all of `Γ` is told true, `φ` is told true. -/
def Entails (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ v : Atom → Four, L.Admits v → (∀ ψ ∈ Γ, (ψ.eval v).toldTrue) → (φ.eval v).toldTrue

/-- `L.Valid φ`: the formula is told true by every valuation. -/
def Valid (φ : Formula Atom) : Prop :=
  ∀ v : Atom → Four, L.Admits v → (φ.eval v).toldTrue

variable {L} {Γ Δ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-- With one formula on the right, multiple-conclusion consequence is ordinary consequence. -/
theorem entailsSome_singleton : L.EntailsSome Γ {φ} ↔ L.Entails Γ φ := by
  simp [EntailsSome, Entails]

/-- What follows from no premises is what is valid. -/
theorem entails_empty : L.Entails ∅ φ ↔ L.Valid φ := by
  simp [Entails, Valid]

theorem entails_singleton : L.Entails {φ} ψ ↔
    ∀ v : Atom → Four, L.Admits v → (φ.eval v).toldTrue → (ψ.eval v).toldTrue := by
  simp [Entails]

/-- Premises follow. -/
theorem Entails.of_mem (h : φ ∈ Γ) : L.Entails Γ φ := fun _ _ hv => hv φ h

/-- What follows from consequences of `Γ` follows from `Γ`. -/
theorem Entails.trans (hΔ : ∀ ψ ∈ Δ, L.Entails Γ ψ) (h : L.Entails Δ φ) : L.Entails Γ φ :=
  fun v hL hv => h v hL fun ψ hψ => hΔ ψ hψ v hL hv

/-- More premises have more consequences. -/
theorem Entails.mono (h : L.Entails Γ φ) (hΓ : Γ ⊆ Δ) : L.Entails Δ φ :=
  h.trans fun _ hψ => .of_mem (hΓ hψ)

/-- FDE admits every valuation. -/
theorem admits_fde (v : Atom → Four) : FDE.Admits v := by simp [Admits, FDE]

/-- LP admits the valuations without gaps. -/
theorem admits_lp {v : Atom → Four} : LP.Admits v ↔ ∀ a, v a ≠ n := by simp [Admits, LP]

/-- K3 admits the valuations without gluts. -/
theorem admits_k3 {v : Atom → Four} : K3.Admits v ↔ ∀ a, v a ≠ b := by simp [Admits, K3]

/-- Classical logic admits the valuations without gluts and gaps. -/
theorem admits_cl {v : Atom → Four} : CL.Admits v ↔ (∀ a, v a ≠ b) ∧ ∀ a, v a ≠ n := by
  simp [Admits, CL]

/-- RMfde admits the valuations that have no gluts or no gaps. -/
theorem admits_rmfde {v : Atom → Four} : RMfde.Admits v ↔ K3.Admits v ∨ LP.Admits v := by
  simp [Admits, RMfde, K3, LP]

/-- Classical valuations belong to every system. -/
theorem admits_of_cl {v : Atom → Four} (h : CL.Admits v) : L.Admits v :=
  have h := admits_cl.mp h
  ⟨fun _ => h.1, fun _ => h.2, fun _ => .inl h.1⟩

/-- A logic with fewer valuations has more consequences. -/
theorem Entails.anti {L' : System} (hL : ∀ v : Atom → Four, L'.Admits v → L.Admits v)
    (h : L.Entails Γ φ) : L'.Entails Γ φ := fun v hv => h v (hL v hv)

/-- First-degree entailments hold in all five logics. -/
theorem Entails.of_fde (h : FDE.Entails Γ φ) : L.Entails Γ φ := h.anti fun v _ => admits_fde v

/-- All five logics are contained in classical logic. -/
theorem Entails.cl (h : L.Entails Γ φ) : CL.Entails Γ φ := h.anti fun _ => admits_of_cl

/-- An entailment holds in `RMfde` iff it holds in both `K3` and `LP`. -/
theorem rmfde_entails_iff : RMfde.Entails Γ φ ↔ K3.Entails Γ φ ∧ LP.Entails Γ φ := by
  simp only [Entails, admits_rmfde, or_imp, forall_and]

/-- The values that a system admits for atoms are closed under the connectives. -/
theorem Admits.eval {v : Atom → Four} (h : L.Admits v) :
    L.Admits (fun φ : Formula Atom => φ.eval v) := by
  have noGluts (h : ∀ a, v a ≠ b) (φ : Formula Atom) : φ.eval v ≠ b := by
    have op : ∀ x y : Four, x ≠ b → y ≠ b → xᶜ ≠ b ∧ x ⊓ y ≠ b ∧ x ⊔ y ≠ b := by decide
    induction φ with
    | atom a => exact h a
    | neg _ ih => exact (op _ _ ih ih).1
    | conj _ _ ih₁ ih₂ => exact (op _ _ ih₁ ih₂).2.1
    | disj _ _ ih₁ ih₂ => exact (op _ _ ih₁ ih₂).2.2
  have noGaps (h : ∀ a, v a ≠ n) (φ : Formula Atom) : φ.eval v ≠ n := by
    have op : ∀ x y : Four, x ≠ n → y ≠ n → xᶜ ≠ n ∧ x ⊓ y ≠ n ∧ x ⊔ y ≠ n := by decide
    induction φ with
    | atom a => exact h a
    | neg _ ih => exact (op _ _ ih ih).1
    | conj _ _ ih₁ ih₂ => exact (op _ _ ih₁ ih₂).2.1
    | disj _ _ ih₁ ih₂ => exact (op _ _ ih₁ ih₂).2.2
  exact ⟨fun hL => noGluts (h.1 hL), fun hL => noGaps (h.2.1 hL),
    fun hL => (h.2.2 hL).imp noGluts noGaps⟩

/-! ### Contraposition -/

/-- The system in which gluts and gaps have changed places. -/
def dual (L : System) : System := ⟨L.gaps, L.gluts, L.mixed⟩

/-- Conflation turns a valuation of a system into a valuation of the dual system. -/
theorem admits_conflation {v : Atom → Four} (h : L.Admits v) :
    L.dual.Admits fun a => (v a).conflation := by
  have h₁ : ∀ x : Four, x ≠ n → x.conflation ≠ b := by decide
  have h₂ : ∀ x : Four, x ≠ b → x.conflation ≠ n := by decide
  exact ⟨fun hL a => h₁ _ (h.2.1 hL a), fun hL a => h₂ _ (h.1 hL a),
    fun hL => (h.2.2 hL).symm.imp (fun h a => h₁ _ (h a)) fun h a => h₂ _ (h a)⟩

private theorem entails_neg (h : L.Entails {φ} ψ) : L.dual.Entails {∼ψ} (∼φ) := by
  rw [entails_singleton] at *
  intro v hv hψ
  have := h _ (admits_conflation hv)
  rw [eval_conflation, eval_conflation] at this
  simp only [conflation, toldTrue_neg, Bool.not_eq_true'] at *
  by_contra hφ
  simp [this (by simpa using hφ)] at hψ

/-- Contraposition: `φ` entails `ψ` iff `∼ψ` entails `∼φ` in the dual system. `FDE`, `RMfde` and
`CL` are their own duals, and `LP` and `K3` are dual to each other. -/
theorem entails_neg_iff : L.dual.Entails {∼ψ} (∼φ) ↔ L.Entails {φ} ψ := by
  refine ⟨fun h => ?_, entails_neg⟩
  have := entails_neg h
  rw [entails_singleton] at *
  exact this

/-- In first-degree entailment, preserving truth is the same as going up in the order of truth.
So falsity is preserved backwards too. -/
theorem fde_entails_iff_le :
    FDE.Entails {φ} ψ ↔ ∀ v : Atom → Four, φ.eval v ≤ ψ.eval v := by
  refine ⟨fun h v => ?_, fun h => entails_singleton.mpr fun v _ => (h v).1⟩
  exact ⟨entails_singleton.mp h v (admits_fde v),
    entails_singleton.mp (entails_neg h) v (admits_fde v)⟩

/-! ### Relational semantics -/

/-- Dunn's relational semantics. An interpretation relates atoms to truth values `true` and
`false`, and an atom can be related to one, both or neither of them. `Relates ρ φ x` says that the
formula `φ` relates to the value `x`. -/
def Relates (ρ : Atom → Bool → Prop) : Formula Atom → Bool → Prop
  | .atom a, x => ρ a x
  | ∼φ, x => Relates ρ φ !x
  | φ ⋏ ψ, true => Relates ρ φ true ∧ Relates ρ ψ true
  | φ ⋏ ψ, false => Relates ρ φ false ∨ Relates ρ ψ false
  | φ ⋎ ψ, true => Relates ρ φ true ∨ Relates ρ ψ true
  | φ ⋎ ψ, false => Relates ρ φ false ∧ Relates ρ ψ false

/-- The two semantics agree on every formula if they agree on the atoms. -/
theorem relates_iff {ρ : Atom → Bool → Prop} {v : Atom → Four}
    (ht : ∀ a, ρ a true ↔ (v a).toldTrue) (hf : ∀ a, ρ a false ↔ (v a).toldFalse)
    (φ : Formula Atom) : (Relates ρ φ true ↔ (φ.eval v).toldTrue) ∧
      (Relates ρ φ false ↔ (φ.eval v).toldFalse) := by
  induction φ with
  | atom a => exact ⟨ht a, hf a⟩
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [Relates, ih₁, ih₂]

/-- Relational and functional semantics define the same consequence relation, for each of the
systems. -/
theorem entails_iff_relational : L.Entails Γ φ ↔ ∀ ρ : Atom → Bool → Prop,
    (L.gluts = false → ∀ a, ¬ (ρ a true ∧ ρ a false)) →
    (L.gaps = false → ∀ a, ρ a true ∨ ρ a false) →
    (L.mixed = false → (∀ a, ¬ (ρ a true ∧ ρ a false)) ∨ ∀ a, ρ a true ∨ ρ a false) →
    (∀ ψ ∈ Γ, Relates ρ ψ true) → Relates ρ φ true := by
  classical
  have hb : ∀ x : Four, x ≠ b ↔ ¬ (x.toldTrue ∧ x.toldFalse) := by decide
  have hn : ∀ x : Four, x ≠ n ↔ x.toldTrue ∨ x.toldFalse := by decide
  constructor
  · intro h ρ h₁ h₂ h₃ hΓ
    let v : Atom → Four := fun a => ⟨decide (ρ a true), decide (ρ a false)⟩
    have agree := relates_iff (ρ := ρ) (v := v) (by simp [v]) (by simp [v])
    refine (agree φ).1.mpr (h v ?_ fun ψ hψ => (agree ψ).1.mp (hΓ ψ hψ))
    simp only [Admits, hb, hn, v, decide_eq_true_eq]
    exact ⟨h₁, h₂, h₃⟩
  · intro h v hv hΓ
    let ρ : Atom → Bool → Prop := fun a x => if x then (v a).toldTrue else (v a).toldFalse
    have agree := relates_iff (ρ := ρ) (v := v) (by simp [ρ]) (by simp [ρ])
    simp only [Admits, hb, hn] at hv
    exact (agree φ).1.mp (h ρ (by simpa [ρ] using hv.1) (by simpa [ρ] using hv.2.1)
      (by simpa [ρ] using hv.2.2) fun ψ hψ => (agree ψ).1.mpr (hΓ ψ hψ))

/-! ### Decidability -/

section Decidable

variable [Fintype Atom] [DecidableEq Atom] (L)

instance (v : Atom → Four) : Decidable (L.Admits v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Four-valued truth tables decide entailment between finite sets. -/
instance (Γ Δ : Finset (Formula Atom)) :
    Decidable (L.EntailsSome (Γ : Set (Formula Atom)) (Δ : Set (Formula Atom))) :=
  inferInstanceAs (Decidable (∀ v : Atom → Four, L.Admits v →
    (∀ φ ∈ Γ, (φ.eval v).toldTrue) → ∃ ψ ∈ Δ, (ψ.eval v).toldTrue))

/-- Four-valued truth tables decide consequence from finitely many premises. -/
instance (Γ : Finset (Formula Atom)) (φ : Formula Atom) : Decidable (L.Entails ↑Γ φ) :=
  inferInstanceAs (Decidable (∀ v : Atom → Four, L.Admits v →
    (∀ ψ ∈ Γ, (ψ.eval v).toldTrue) → (φ.eval v).toldTrue))

instance (φ : Formula Atom) : Decidable (L.Valid φ) :=
  inferInstanceAs (Decidable (∀ v : Atom → Four, L.Admits v → (φ.eval v).toldTrue))

end Decidable

end System

end ParaconsistentLogic
