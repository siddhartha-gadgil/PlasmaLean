/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptApproach

/-! # Choose a detector kernel narrower than the time scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open MaxwellGroup.Kernel Bath.Burn.Rel.Flight.Species
variable {U : State} {B : Space → Space} {k : MaxwellGroup.Kernel} {h : ℝ}

/-- On each positive time slice one may take a test kernel supported
in a ball of radius at most `t^2` with prescribed energy norm error. -/
theorem choose (U : State) {t : ℝ} (p : 0 < t) :
    ∃ k : MaxwellGroup.Kernel, k.UnitAt (t^2) ∧ ‖U - k.blend U‖ ≤ t := by
  obtain ⟨δ,m,e⟩ := Metric.continuousAt_iff.mp
    (moved_cont.continuousAt (x:=((0:Space),U))) t p
  have v := regularizer_unit (lt_min m (sq_pos_of_pos p))
  refine ⟨_,⟨v.pos,v.mass,fun x a => v.radius x ((min_le_right ..).trans a)⟩,?_⟩
  rw [norm_sub_rev]
  refine blend_close v U U ?_
  intro x hx
  have j : dist (x,U) ((0:Space),U) < δ := by
    simpa [Prod.dist_eq] using lt_of_lt_of_le hx (min_le_left _ _)
  simpa only [moved_zero,dist_eq_norm] using (e j).le

def probe (k : MaxwellGroup.Kernel) (U : State) (x : Space) : Space :=
  readB (k.observe U x)

theorem read_magnetic (y : Space) : readB (magnetic y) = y := by
  ext i
  fin_cases i <;> simp [readB,magnetic]

theorem probe_eq (u : ∀ᵐ x, U x = magnetic (B x)) (k : MaxwellGroup.Kernel) :
    ∀ᵐ x, k.blend U x = magnetic (probe k U x) := by
  filter_upwards [k.blend_observe U] with x hx
  rw [hx,probe,Kernel.observe,← readB.integral_comp_comm (k.observe_int U x),
    ← magnetic.integral_comp_comm (readB.integrable_comp (k.observe_int U x))]
  apply integral_congr_ae
  filter_upwards [u] with y hy
  rw [hy,map_smul,read_magnetic,map_smul]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
