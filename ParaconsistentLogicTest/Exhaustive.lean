/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ParaconsistentLogic

/-! Truth tables as a decision procedure: a table of laws against logics, evaluated by `decide`.
Every statement below runs through all four-valued valuations of the atoms involved. -/

namespace ParaconsistentLogicTest

open ParaconsistentLogic System

abbrev p : Formula (Fin 2) := .atom 0
abbrev q : Formula (Fin 2) := .atom 1

/-- In which systems an entailment holds, in the order FDE, RMfde, LP, K₃, classical logic. -/
def verdict (Γ : Finset (Formula (Fin 2))) (φ : Formula (Fin 2)) : List Bool :=
  [FDE, RMfde, LP, K3, CL].map fun L => decide (L.Entails ↑Γ φ)

/-! ### Entailments -/

-- Valid everywhere: lattice laws, double negation, De Morgan.
example : verdict {p ⋏ q} p = [true, true, true, true, true] := by decide
example : verdict {p} (p ⋎ q) = [true, true, true, true, true] := by decide
example : verdict {p, q} (p ⋏ q) = [true, true, true, true, true] := by decide
example : verdict {∼∼p} p = [true, true, true, true, true] := by decide
example : verdict {∼(p ⋏ q)} (∼p ⋎ ∼q) = [true, true, true, true, true] := by decide
example : verdict {∼p ⋏ ∼q} (∼(p ⋎ q)) = [true, true, true, true, true] := by decide
example : verdict {p ⇒ q} (∼q ⇒ ∼p) = [true, true, true, true, true] := by decide

-- Explosion, modus ponens, modus tollens and disjunctive syllogism need the absence of gluts.
example : verdict {p, ∼p} q = [false, false, false, true, true] := by decide
example : verdict {p, p ⇒ q} q = [false, false, false, true, true] := by decide
example : verdict {∼q, p ⇒ q} (∼p) = [false, false, false, true, true] := by decide
example : verdict {p ⋎ q, ∼p} q = [false, false, false, true, true] := by decide
-- So does proof by cases with the material conditional.
example : verdict {p ⇒ q, ∼p ⇒ q} q = [false, false, false, true, true] := by decide

-- Excluded middle and identity need the absence of gaps.
example : verdict ∅ (p ⋎ ∼p) = [false, false, true, false, true] := by decide
example : verdict ∅ (p ⇒ p) = [false, false, true, false, true] := by decide
example : verdict {p} (q ⋎ ∼q) = [false, false, true, false, true] := by decide

-- Valid formulas of LP: contraction, Peirce's law and even the formula for modus ponens.
example : verdict ∅ ((p ⇒ p ⇒ q) ⇒ (p ⇒ q)) = [false, false, true, false, true] := by decide
example : verdict ∅ (((p ⇒ q) ⇒ p) ⇒ p) = [false, false, true, false, true] := by decide
example : verdict ∅ (p ⋏ (p ⇒ q) ⇒ q) = [false, false, true, false, true] := by decide
example : verdict ∅ (p ⋏ ∼p ⇒ q) = [false, false, true, false, true] := by decide

-- The entailment that separates FDE from the common part of LP and K₃.
example : verdict {p ⋏ ∼p} (q ⋎ ∼q) = [false, true, true, true, true] := by decide

-- With a side formula, as an instance of the same principle.
example : verdict {p ⋏ ∼p ⋎ q} (∼q ⋎ q) = [false, true, true, true, true] := by decide

-- Fallacies stay fallacies.
example : verdict {p ⇒ q} (q ⇒ p) = [false, false, false, false, false] := by decide

-- The material conditional is transitive only without gluts.
example : let a : Fin 3 → Formula (Fin 3) := .atom
    [FDE, RMfde, LP, K3, CL].map (fun L => decide (L.Entails
      ↑({a 0 ⇒ a 1, a 1 ⇒ a 2} : Finset (Formula (Fin 3))) (a 0 ⇒ a 2))) =
    [false, false, false, true, true] := by decide

/-! ### All small formulas -/

/-- The literals and their conjunctions and disjunctions. -/
def small : List (Formula (Fin 2)) :=
  let l := [p, q, ∼p, ∼q]
  l ++ l.flatMap fun φ => l.flatMap fun ψ => [φ ⋏ ψ, φ ⋎ ψ]

example : small.length = 36 := by decide

-- FDE has no valid formulas, and the valid formulas of LP are the classical ones.
example : ∀ φ ∈ small, ¬ FDE.Valid φ ∧ (LP.Valid φ ↔ CL.Valid φ) := by decide

-- A formula entails another one in FDE iff its value is never above that of the other.
example : ∀ φ ∈ small, ∀ ψ ∈ [p, p ⋎ q, p ⋏ ∼p, q ⋎ ∼q],
    ((∀ v : Fin 2 → Four, (φ.eval v).toldTrue → (ψ.eval v).toldTrue) ↔
      ∀ v : Fin 2 → Four, φ.eval v ≤ ψ.eval v) := by decide

/-! ### The calculus

The calculus is complete, so derivability can be decided by truth tables. -/

example : FDE.Derivable {p ⋏ (q ⋎ ∼p)} {p ⋏ q ⋎ p ⋏ ∼p} := by decide
example : ¬ FDE.Derivable {p, ∼p} {q} := by decide
example : ¬ LP.Derivable {p, ∼p} {q} := by decide
example : K3.Derivable {p, ∼p} {q} := by decide
example : LP.Derivable 0 {p, ∼p} := by decide
example : ¬ K3.Derivable 0 {p, ∼p} := by decide
example : RMfde.Derivable {p, ∼p} {q, ∼q} := by decide
example : ¬ FDE.Derivable {p, ∼p} {q, ∼q} := by decide
example : ¬ RMfde.Derivable {p, ∼p} 0 ∧ ¬ RMfde.Derivable 0 {p, ∼p} := by decide

end ParaconsistentLogicTest
