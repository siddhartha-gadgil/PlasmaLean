/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnShift

/-! # Propagation of planar symmetry to the observed Lorentz fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open MaxwellGroup.Kernel

variable {k : MaxwellGroup.Kernel} {n y : Space} {b W h t : ℝ}

theorem Invariant.neg {U : MaxwellGroup.State} (e : Invariant y b U) : Invariant y b (-U) := by
  rw [invariant_iff] at e ⊢
  change localization 0 b (MaxwellGroup.Kernel.slide (-y) (-U) - -U) = 0
  rw [map_neg,← neg_sub',map_neg]
  exact neg_eq_zero.mpr e

theorem Invariant.forced {U : MaxwellGroup.State} {G : ℝ → MaxwellGroup.State}
    (a : Invariant y b U) (d : ∀ s, Invariant y b (G s)) (c : Continuous G) (ht : 0 ≤ t) :
    Invariant y (b-t) (MaxwellGroup.forced U G t) := by
  rw [invariant_iff,moved_forced _ _ (c.intervalIntegrable _ _)]
  have l := local_stability (u := moved (-y) U) (v := U) (g := fun s => moved (-y) (G s))
    (j := G) 0 (b-t) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
    (((MaxwellGroup.Kernel.slide (-y)).continuous.comp c).intervalIntegrable _ _) (c.intervalIntegrable _ _)
  rw [sub_add_cancel,invariant_iff.mp a,norm_zero] at l
  have z (s : ℝ) : localization 0 b (moved (-y) (G s) - G s) = 0 :=
    invariant_iff.mp (d s)
  simp_rw [z,norm_zero] at l
  exact norm_le_zero_iff.mp (by simpa using l)

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R : ℝ} {p : 0 ≤ T}
    {D : Field} {F : ℝ → Total → Total} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {u : History T} {f : ℝ → Total}
    (r : Model m q pm k p D n W ρ M N P R F x₀ u₀ u f)

include r

theorem Model.invariant (unit : k.UnitAt h) (small : h ≤ 1) (e : ⟪y,n⟫ = 0)
    (inside : b+1 + ‖y‖ ≤ W) (a : Invariant y b u₀) (t : MaxwellGroup.Window T) :
    Invariant y (b-t.val) (u t) := by
  rw [r.field.equation t]
  apply a.forced _ (extend_cont _ _) t.property.1
  exact fun _ => (source_shift unit small e inside _).neg

theorem Model.observed (unit : k.UnitAt h) (small : h ≤ 1) (e : ⟪y,n⟫ = 0)
    (inside : b+2 + ‖y‖ ≤ W) (a : Invariant y (b+1) u₀)
    (ht : t ∈ Icc 0 T) {x : Space} (hx : x ∈ closedBall (0:Space) (b-t)) :
    k.observePath u (projIcc 0 T p t) (x+y) = k.observePath u (projIcc 0 T p t) x := by
  rw [projIcc_of_mem p ht]
  have z := r.invariant unit small e (by linarith : b+1+1+‖y‖ ≤ W) a ⟨t,ht⟩
  change Invariant y (b+1-t) (u ⟨t,ht⟩) at z
  rw [show b+1-t = b-t+1 by ring] at z
  exact z.observe unit small hx

theorem Model.fields (unit : k.UnitAt h) (small : h ≤ 1) (e : ⟪y,n⟫ = 0)
    (inside : b+2 + ‖y‖ ≤ W) (a : Invariant y (b+1) u₀)
    (c : ∀ s x, D.val s (x+y) = D.val s x)
    (ht : t ∈ Icc 0 T) {x : Space} (hx : x ∈ closedBall (0:Space) (b-t)) :
    (E k p u).val t (x+y) = (E k p u).val t x ∧
    (B k p D u).val t (x+y) = (B k p D u).val t x := by
  have j := r.observed unit small e inside a ht hx
  exact ⟨congrArg readE j,congrArg₂ (· + ·) (congrArg readB j) (c t x)⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
