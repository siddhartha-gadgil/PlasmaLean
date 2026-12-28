/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionReturns

/-! # Uniform radius and field floors prior to selecting the amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open Flights

/-- All three quantities are measured in the reference coordinates. -/
def safety (p : Poly) (z : Space) :=
  min (√(r2 z)) (min ‖target p z‖ (dist z (circle 0)))

theorem safety_continuous (p : Poly) {z : Space} (hz : z ∈ domain) :
    ContinuousAt (safety p) z :=
  (hasFDerivAt_r2 z).continuousAt.sqrt.min
    ((target_analytic p hz).continuousAt.norm.min (continuousAt_id.dist continuousAt_const))

/-- A positive field and geometric margin on an open set chosen before
both pressure levels, both winding periods, and the field amplitude. -/
theorem safety_open {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (i : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : circle 0 ∈ core R z) :
    ∃ (ρ : ℝ) (W : Set Space), 0 < ρ ∧ IsOpen W ∧ range (torusMap R z) ⊆ W ∧
      ∀ y ∈ W, 3*ρ < √(r2 y) ∧ 3*ρ < ‖target p y‖ ∧ 3*ρ < dist y (circle 0) := by
  obtain ⟨seed⟩ := i.immersed ak
  have sub : range (torusMap R z) ⊆ domain := fun _ h => i.in_domain h
  have pos (y : Space) (hy : y ∈ range (torusMap R z)) : 0 < safety p y := by
    refine lt_min (Real.sqrt_pos.mpr (sub hy)) (lt_min (norm_pos_iff.mpr ?_)
      (dist_pos.mpr ?_))
    · obtain ⟨u,rfl⟩ := hy
      obtain ⟨a,_,e⟩ := seed.vel u
      intro h
      rw [Function.comp_apply,h,smul_zero,← map_zero (fderiv ℝ (torusMap R z) u)] at e
      have eq := congrArg Prod.snd (seed.imm u e)
      simp at eq
    · intro eq
      exact (pathComponentIn_subset ax) (eq ▸ hy)
  have cp := i.2.2.2.2.1.periodicTorus.isCompact_range_torusMap
  obtain ⟨x,hx,m⟩ := cp.exists_isMinOn (range_nonempty _)
    (fun y hy => (safety_continuous p (sub hy)).continuousWithinAt)
  let ρ := safety p x/4
  have margin (y) (hy : y ∈ range (torusMap R z)) : 3*ρ < safety p y :=
    lt_of_lt_of_le (by unfold ρ; linarith [pos x hx]) (m hy)
  refine ⟨ρ,interior {y | 3*ρ < safety p y},div_pos (pos x hx) (by norm_num),
    isOpen_interior,?_,?_⟩
  · intro y hy
    exact mem_interior_iff_mem_nhds.mpr ((safety_continuous p (sub hy)).eventually
      (lt_mem_nhds (margin y hy)))
  intro y hy
  have l : 3*ρ < safety p y := interior_subset hy
  simpa [safety,lt_min_iff] using l

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
