/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ParaconsistentLogic.Semantics

/-!
# What fails in a paraconsistent logic, and what is recovered

A logic is paraconsistent if a contradiction does not entail everything. This file proves which of
the systems are paraconsistent, what else has to go with explosion, and how much of classical logic
comes back when the atoms behave classically.

See G. Priest, *The logic of paradox* (1979), for `LP`. The theorem
`System.cl_entailsSome_iff_lp_atoms` is due to J. Beall, *Multiple-conclusion LP and default
classicality* (2011), and the other recapture theorems are variants of it.

## Main results

* `System.explosion_iff`, `System.modusPonens_iff`, `System.disjunctiveSyllogism_iff`: explosion,
  modus ponens for the material conditional and disjunctive syllogism are valid exactly in the
  systems without gluts.
* `System.excludedMiddle_iff`: excluded middle is valid exactly in the systems without gaps.
* `System.lp_valid_iff`: the valid formulas of `LP` are exactly the classical tautologies.
* `System.k3_entails_absurd_iff`: the contradictions of `K3` are exactly the classical ones.
* `System.not_fde_valid`: `FDE` has no valid formulas.
* `System.exists_mem_atoms_of_fde_entails`: if `φ` entails `ψ` in `FDE`, they share an atom.
* `modusPonens_of_ne_glut`: modus ponens is correct at every valuation that gives the antecedent
  no glut.
* `System.cl_entailsSome_iff_lp`, `System.cl_entailsSome_iff_k3`,
  `System.cl_entailsSome_iff_fde`:
  classical logic is `LP` up to contradictions between atoms, and `K3` up to gaps of atoms.
* `System.cl_entailsSome_iff_lp_atoms`: for `LP` the contradictions between atoms of the premises
  are enough.
* `System.exists_inconsistent_nontrivial_theory_iff`: a system has a theory that is inconsistent
  and not trivial iff it allows gluts.
-/

@[expose] public section

namespace ParaconsistentLogic

universe u

variable {Atom : Type u}

open Formula Four

/-! ### Correctness at a single valuation -/

section Pointwise

variable {v : Atom → Four} {φ ψ : Formula Atom}

/-- Modus ponens is correct at a valuation that does not make the antecedent a glut. -/
theorem modusPonens_of_ne_glut (h : φ.eval v ≠ b) (hφ : (φ.eval v).toldTrue)
    (hi : ((φ ⇒ ψ).eval v).toldTrue) : (ψ.eval v).toldTrue := by
  rw [toldTrue_material] at hi
  revert h hφ hi
  generalize φ.eval v = x, ψ.eval v = y
  revert x y; decide

/-- Disjunctive syllogism is correct at a valuation that does not make the denied disjunct a
glut. -/
theorem disjunctiveSyllogism_of_ne_glut (h : φ.eval v ≠ b) (hd : ((φ ⋎ ψ).eval v).toldTrue)
    (hn : ((∼φ).eval v).toldTrue) : (ψ.eval v).toldTrue := by
  rw [toldTrue_disj] at hd
  rw [toldTrue_neg] at hn
  revert h hd hn
  generalize φ.eval v = x, ψ.eval v = y
  revert x y; decide

end Pointwise

namespace System

variable {L : System}

/-! ### Explosion, modus ponens, disjunctive syllogism -/

/-- In a system without gluts a contradiction entails everything. -/
theorem entails_explosion (hL : L.gluts = false) (φ ψ : Formula Atom) :
    L.Entails {φ, ∼φ} ψ := fun v hv h => by
  have h₁ := h φ (by simp)
  have h₂ := h (∼φ) (by simp)
  exact absurd (Four.ext h₁ h₂) (hv.eval.1 hL φ)

/-- Modus ponens for the material implication holds in every system without gluts. -/
theorem entails_modusPonens (hL : L.gluts = false) (φ ψ : Formula Atom) :
    L.Entails {φ, φ ⇒ ψ} ψ := fun v hv h =>
  modusPonens_of_ne_glut (hv.eval.1 hL φ) (h φ (by simp)) (h (φ ⇒ ψ) (by simp))

/-- Disjunctive syllogism holds in every system without gluts. -/
theorem entails_disjunctiveSyllogism (hL : L.gluts = false) (φ ψ : Formula Atom) :
    L.Entails {φ ⋎ ψ, ∼φ} ψ := fun v hv h =>
  disjunctiveSyllogism_of_ne_glut (hv.eval.1 hL φ) (h (φ ⋎ ψ) (by simp)) (h (∼φ) (by simp))

/-- If gluts are allowed, one atom can be a glut and another one false. -/
theorem exists_glut (hL : L.gluts = true) {p q : Atom} (hpq : p ≠ q) :
    ∃ v : Atom → Four, L.Admits v ∧ v p = b ∧ v q = f := by
  classical
  refine ⟨fun a => if a = p then b else f, ⟨by simp [hL], fun _ a => ?_, fun _ => .inr fun a => ?_⟩,
    by simp, by simp [hpq.symm]⟩ <;>
  · by_cases h : a = p <;> simp [h]

/-- Explosion for two different atoms is valid iff the system has no gluts. -/
theorem explosion_iff {p q : Atom} (hpq : p ≠ q) :
    L.Entails {.atom p, ∼(.atom p)} (.atom q) ↔ L.gluts = false := by
  refine ⟨fun h => ?_, fun h => entails_explosion h _ _⟩
  by_contra hL
  obtain ⟨v, hv, hp, hq⟩ := exists_glut (by simpa using hL) hpq
  simpa [hq] using h v hv (by simp [hp])

/-- Modus ponens for the material conditional is valid iff the system has no gluts. -/
theorem modusPonens_iff {p q : Atom} (hpq : p ≠ q) :
    L.Entails {.atom p, .atom p ⇒ .atom q} (.atom q) ↔ L.gluts = false := by
  refine ⟨fun h => ?_, fun h => entails_modusPonens h _ _⟩
  by_contra hL
  obtain ⟨v, hv, hp, hq⟩ := exists_glut (by simpa using hL) hpq
  simpa [hq] using h v hv (by simp [hp])

/-- Disjunctive syllogism is valid iff the system has no gluts. -/
theorem disjunctiveSyllogism_iff {p q : Atom} (hpq : p ≠ q) :
    L.Entails {.atom p ⋎ .atom q, ∼(.atom p)} (.atom q) ↔ L.gluts = false := by
  refine ⟨fun h => ?_, fun h => entails_disjunctiveSyllogism h _ _⟩
  by_contra hL
  obtain ⟨v, hv, hp, hq⟩ := exists_glut (by simpa using hL) hpq
  simpa [hq] using h v hv (by simp [hp])

/-- Excluded middle holds for all formulas in a system without gaps. -/
theorem valid_excludedMiddle (hL : L.gaps = false) (φ : Formula Atom) : L.Valid (φ ⋎ ∼φ) :=
  fun v hv => by
    have h : φ.eval v ≠ n := hv.eval.2.1 hL φ
    simp only [toldTrue_disj, toldTrue_neg]
    revert h
    generalize φ.eval v = x
    revert x; decide

/-- Excluded middle for an atom is valid iff the system has no gaps. -/
theorem excludedMiddle_iff (p : Atom) : L.Valid (.atom p ⋎ ∼(.atom p)) ↔ L.gaps = false := by
  refine ⟨fun h => ?_, fun h => valid_excludedMiddle h _⟩
  by_contra hL
  have := h (fun _ => n) ⟨fun _ _ => by simp, fun h => absurd h hL, fun _ => .inl fun _ => by simp⟩
  simp at this

/-! ### Valid formulas and contradictions -/

/-- A valuation without gaps contains the information of a classical valuation. -/
theorem exists_cl_infoLE {v : Atom → Four} (hv : LP.Admits v) :
    ∃ w : Atom → Four, CL.Admits w ∧ ∀ a, (w a).InfoLE (v a) := by
  refine ⟨fun a => if (v a).toldTrue then t else f, admits_cl.mpr ⟨fun a => ?_, fun a => ?_⟩,
    fun a => ?_⟩
  · split <;> decide
  · split <;> decide
  · have := admits_lp.mp hv a
    dsimp only
    revert this
    generalize v a = x
    revert x; decide

/-- A valuation without gluts can be extended to a classical valuation. -/
theorem exists_cl_infoGE {v : Atom → Four} (hv : K3.Admits v) :
    ∃ w : Atom → Four, CL.Admits w ∧ ∀ a, (v a).InfoLE (w a) := by
  refine ⟨fun a => if (v a).toldTrue then t else f, admits_cl.mpr ⟨fun a => ?_, fun a => ?_⟩,
    fun a => ?_⟩
  · split <;> decide
  · split <;> decide
  · have := admits_k3.mp hv a
    dsimp only
    revert this
    generalize v a = x
    revert x; decide

/-- The valid formulas of `LP` are exactly the classical tautologies (Priest 1979). -/
theorem lp_valid_iff {φ : Formula Atom} : LP.Valid φ ↔ CL.Valid φ := by
  refine ⟨fun h v hv => h v (admits_of_cl hv), fun h v hv => ?_⟩
  obtain ⟨w, hw, hle⟩ := exists_cl_infoLE hv
  exact (eval_infoLE hle φ).1 (h w hw)

/-- `K3` and classical logic have the same unsatisfiable sets of formulas. This is the counterpart
of `lp_valid_iff` on the side of the premises. -/
theorem k3_entails_absurd_iff {Γ : Set (Formula Atom)} :
    K3.EntailsSome Γ ∅ ↔ CL.EntailsSome Γ ∅ := by
  simp only [EntailsSome, Set.mem_empty_iff_false, false_and, exists_false]
  refine ⟨fun h v hv => h v (admits_of_cl hv), fun h v hv hΓ => ?_⟩
  obtain ⟨w, hw, hle⟩ := exists_cl_infoGE hv
  exact h w hw fun φ hφ => (eval_infoLE hle φ).1 (hΓ φ hφ)

/-- If every atom is a gap, then so is every formula. -/
theorem eval_gap (φ : Formula Atom) : φ.eval (fun _ => n) = n := by
  induction φ <;> simp_all only [Formula.eval] <;> decide

/-- If every atom is a glut, then so is every formula. -/
theorem eval_glut (φ : Formula Atom) : φ.eval (fun _ => b) = b := by
  induction φ <;> simp_all only [Formula.eval] <;> decide

/-- A system with gaps has no valid formulas. In particular `FDE` and `K3` have none. -/
theorem not_valid (hL : L.gaps = true) (φ : Formula Atom) : ¬ L.Valid φ := fun h => by
  have := h (fun _ => n) ⟨fun _ _ => by simp, by simp [hL], fun _ => .inl fun _ => by simp⟩
  simp [eval_gap] at this

/-- FDE has no valid formulas. -/
theorem not_fde_valid (φ : Formula Atom) : ¬ FDE.Valid φ := not_valid rfl φ

/-- In a system with gluts every set of formulas is satisfiable. -/
theorem not_entails_absurd (hL : L.gluts = true) (Γ : Set (Formula Atom)) :
    ¬ L.EntailsSome Γ ∅ := fun h => by
  obtain ⟨_, h, _⟩ := h (fun _ => b)
    ⟨by simp [hL], fun _ _ => by simp, fun _ => .inr fun _ => by simp⟩ fun φ _ => by
      simp [eval_glut]
  exact h

/-- Variable sharing: in first-degree entailment premise and conclusion have an atom in common. -/
theorem exists_mem_atoms_of_fde_entails {φ ψ : Formula Atom} (h : FDE.Entails {φ} ψ) :
    ∃ a, a ∈ φ.atoms ∧ a ∈ ψ.atoms := by
  classical
  by_contra! hno
  have := h (fun a => if a ∈ φ.atoms then b else n) (admits_fde _) (by
    rintro _ rfl
    rw [eval_congr (w := fun _ => b) fun a ha => by simp [ha], eval_glut])
  rw [eval_congr (w := fun _ => n) fun a ha => ?_, eval_gap] at this
  · exact absurd this (by decide)
  · have : a ∉ φ.atoms := fun h => hno a h ha
    simp [this]

/-! ### Classical recapture -/

/-- The contradictions `a ⋏ ∼a` between atoms. -/
def atomicContradictions (Atom : Type u) : Set (Formula Atom) :=
  Set.range fun a => .atom a ⋏ ∼(.atom a)

/-- The instances `a ⋎ ∼a` of excluded middle for atoms. -/
def atomicExcludedMiddle (Atom : Type u) : Set (Formula Atom) :=
  Set.range fun a => .atom a ⋎ ∼(.atom a)

variable {Γ Δ : Set (Formula Atom)}

/-- `Δ` follows classically from `Γ` iff `Δ`, or else a contradiction between atoms, follows in
`LP`. -/
theorem cl_entailsSome_iff_lp :
    CL.EntailsSome Γ Δ ↔ LP.EntailsSome Γ (Δ ∪ atomicContradictions Atom) := by
  constructor
  · intro h v hv hΓ
    by_cases hg : ∀ a, v a ≠ b
    · obtain ⟨ψ, hψ, hT⟩ := h v (admits_cl.mpr ⟨hg, admits_lp.mp hv⟩) hΓ
      exact ⟨ψ, .inl hψ, hT⟩
    · obtain ⟨a, ha⟩ := not_forall_not.mp hg
      exact ⟨_, .inr ⟨a, rfl⟩, by simp [ha]⟩
  · intro h v hv hΓ
    obtain ⟨ψ, hψ | ⟨a, rfl⟩, hT⟩ := h v (admits_of_cl hv) hΓ
    · exact ⟨ψ, hψ, hT⟩
    · have := (admits_cl.mp hv).1 a
      simp only [toldTrue_conj, toldTrue_neg, eval_atom, Bool.and_eq_true] at hT
      exact absurd (Four.ext hT.1 hT.2) this

/-- Beall's theorem: `Δ` follows classically from `Γ` iff `Δ`, or else a contradiction between atoms
that occur in `Γ`, follows in `LP`. -/
theorem cl_entailsSome_iff_lp_atoms : CL.EntailsSome Γ Δ ↔
    LP.EntailsSome Γ (Δ ∪ {ψ | ∃ φ ∈ Γ, ∃ a ∈ φ.atoms, ψ = .atom a ⋏ ∼(.atom a)}) := by
  constructor
  · intro h v hv hΓ
    by_cases hg : ∃ φ ∈ Γ, ∃ a ∈ φ.atoms, v a = b
    · obtain ⟨φ, hφ, a, ha, hb⟩ := hg
      exact ⟨_, .inr ⟨φ, hφ, a, ha, rfl⟩, by simp [hb]⟩
    · -- A classical valuation below `v` agrees with `v` on the atoms of `Γ`.
      push Not at hg
      obtain ⟨w, hw, hle⟩ := exists_cl_infoLE hv
      have key : ∀ x y : Four, x.InfoLE y → x ≠ n → y ≠ b → x = y := by decide
      obtain ⟨ψ, hψ, hT⟩ := h w hw fun φ hφ => by
        rw [eval_congr fun a ha => key _ _ (hle a) ((admits_cl.mp hw).2 a) (hg φ hφ a ha)]
        exact hΓ φ hφ
      exact ⟨ψ, .inl hψ, (eval_infoLE hle ψ).1 hT⟩
  · refine fun h => cl_entailsSome_iff_lp.mpr fun v hv hΓ => ?_
    obtain ⟨ψ, hψ | ⟨_, _, a, _, rfl⟩, hT⟩ := h v hv hΓ
    · exact ⟨ψ, .inl hψ, hT⟩
    · exact ⟨_, .inr ⟨a, rfl⟩, hT⟩

/-- `Δ` follows classically from `Γ` iff it follows in `K3` from `Γ` and excluded middle for
atoms. -/
theorem cl_entailsSome_iff_k3 :
    CL.EntailsSome Γ Δ ↔ K3.EntailsSome (Γ ∪ atomicExcludedMiddle Atom) Δ := by
  have hn : ∀ x : Four, (x.toldTrue || x.toldFalse) = true ↔ x ≠ n := by decide
  constructor
  · intro h v hv hΓ
    refine h v (admits_cl.mpr ⟨admits_k3.mp hv, fun a => ?_⟩) fun φ hφ => hΓ φ (.inl hφ)
    exact (hn _).mp (hΓ _ (.inr ⟨a, rfl⟩))
  · intro h v hv hΓ
    refine h v (admits_of_cl hv) ?_
    rintro φ (hφ | ⟨a, rfl⟩)
    · exact hΓ φ hφ
    · exact (hn _).mpr ((admits_cl.mp hv).2 a)

/-- In `FDE` both assumptions are needed to get classical logic. -/
theorem cl_entailsSome_iff_fde : CL.EntailsSome Γ Δ ↔
    FDE.EntailsSome (Γ ∪ atomicExcludedMiddle Atom) (Δ ∪ atomicContradictions Atom) := by
  rw [cl_entailsSome_iff_lp]
  have hn : ∀ x : Four, (x.toldTrue || x.toldFalse) = true ↔ x ≠ n := by decide
  constructor
  · intro h v _ hΓ
    refine h v (admits_lp.mpr fun a => ?_) fun φ hφ => hΓ φ (.inl hφ)
    exact (hn _).mp (hΓ _ (.inr ⟨a, rfl⟩))
  · intro h v hv hΓ
    refine h v (admits_fde v) ?_
    rintro φ (hφ | ⟨a, rfl⟩)
    · exact hΓ φ hφ
    · exact (hn _).mpr (admits_lp.mp hv a)

/-! ### Theories -/

/-- A theory of `L` contains everything that it entails. -/
def IsTheory (L : System) (T : Set (Formula Atom)) : Prop := ∀ φ, L.Entails T φ → φ ∈ T

/-- A set of formulas is inconsistent if it contains some formula together with its negation. -/
def Inconsistent (T : Set (Formula Atom)) : Prop := ∃ φ, φ ∈ T ∧ ∼φ ∈ T

/-- The set of all consequences of `Γ`. -/
def consequences (L : System) (Γ : Set (Formula Atom)) : Set (Formula Atom) :=
  {φ | L.Entails Γ φ}

/-- The consequences of a set form a theory. -/
theorem isTheory_consequences (L : System) (Γ : Set (Formula Atom)) :
    L.IsTheory (L.consequences Γ) := fun _ h => h.trans fun _ hψ => hψ

/-- What a valuation tells true is a theory. -/
theorem isTheory_toldTrue {v : Atom → Four} (hv : L.Admits v) :
    L.IsTheory {φ | (φ.eval v).toldTrue} := fun _ h => h v hv fun _ hψ => hψ

/-- In a system without gluts an inconsistent theory is trivial: it contains every formula. -/
theorem IsTheory.eq_univ (hL : L.gluts = false) {T : Set (Formula Atom)} (hT : L.IsTheory T)
    (hi : Inconsistent T) : T = Set.univ := by
  obtain ⟨φ, h₁, h₂⟩ := hi
  exact Set.eq_univ_of_forall fun ψ => hT ψ ((entails_explosion hL φ ψ).mono (by
    rintro _ (rfl | rfl) <;> assumption))

/-- With at least two atoms, a system has a theory that is inconsistent but not trivial iff it
allows gluts. -/
theorem exists_inconsistent_nontrivial_theory_iff [Nontrivial Atom] :
    (∃ T : Set (Formula Atom), L.IsTheory T ∧ Inconsistent T ∧ T ≠ Set.univ) ↔
      L.gluts = true := by
  constructor
  · rintro ⟨T, hT, hi, hne⟩
    by_contra hL
    exact hne (hT.eq_univ (by simpa using hL) hi)
  · intro hL
    obtain ⟨p, q, hpq⟩ := exists_pair_ne Atom
    obtain ⟨v, hv, hp, hq⟩ := exists_glut hL hpq
    refine ⟨_, isTheory_toldTrue hv, ⟨.atom p, ?_, ?_⟩, fun h => ?_⟩
    · simp [hp]
    · simp [hp]
    · have : Formula.atom q ∈ {φ : Formula Atom | (φ.eval v).toldTrue} := h ▸ Set.mem_univ _
      simp [hq] at this

end System

end ParaconsistentLogic
