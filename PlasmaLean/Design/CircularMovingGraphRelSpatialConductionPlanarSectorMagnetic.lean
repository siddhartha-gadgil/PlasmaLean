/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorFlat

/-! # Opening comparison for the normal kinetic moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


/-- The normal component of the relativistic acceleration. -/
def normalResponse (m : ℝ) (E B p : Space) :=
  (fderiv ℝ (V m) p (E + cross (V m p) B)) 2

theorem normalResponse_cont {m : ℝ} (hm : 0 < m) (E B : Space) :
    Continuous (normalResponse m E B) := by
  have d := (V_smooth hm).continuous_fderiv (by simp)
  have c := (V_smooth hm).continuous
  unfold normalResponse
  simp_rw [← crossBilinear_apply]
  fun_prop

theorem normalResponse_bound {m : ℝ} (hm : 0 < m) (E B p : Space) :
    |normalResponse m E B p| ≤ (‖E‖ + ‖B‖)/m := by
  rw [← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ _).trans
  apply (derivative_le hm _ _).trans
  apply div_le_div_of_nonneg_right _ hm.le
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((Fields.norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (V_bound hm p))))

theorem normalResponse_add (m : ℝ) (E B E' B' p : Space) :
    normalResponse m (E+E') (B+B') p = normalResponse m E B p + normalResponse m E' B' p := by
  simp only [normalResponse,← crossBilinear_apply,map_add,PiLp.add_apply]
  ring

/-- A tangent electric field and any magnetic field preserve the
oddness of the normal acceleration under the tangent half-turn. -/
theorem normalResponse_odd {m : ℝ} (hm : 0 < m) {E : Space} (h : E 2 = 0)
    (B p : Space) :
    normalResponse m E B (halfTurn p) = -normalResponse m E B p := by
  unfold normalResponse
  rw [velocity_deriv hm,velocity_deriv hm,inverse_deriv hm,inverse_deriv hm]
  simp [cross,cross_apply,V,Collision.H,halfTurn,Perturb.flip_apply,
    PiLp.inner_apply,Fin.sum_univ_three,h]
  ring

theorem incident_electric (H : ℝ → Space) (z : ℝ × ℝ) :
    Line.electric H 0 z 2 = 0 := by
  simp [Line.electric,recoverE,Line.normal,Line.mode,Line.driven]

theorem normal_derivative {p : Space} (hp : p ∈ closedBall 0 L) (i : Fin 6)
    (E B : Space) (e : ℝ) :
    fderiv ℝ (normalSpeed L i) p (Change.force e E B i p) =
      charges e i * normalResponse (masses i) E B p := by
  let G := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 => ℝ) 2
  have v := ((V_smooth (masses_pos i)).differentiable (by simp) p).hasFDerivAt
  rw [(normalSpeed_local hp i).fderiv_eq]
  change fderiv ℝ (G ∘ V (masses i)) p _ = _
  rw [(G.hasFDerivAt.comp p v).fderiv]
  simp [Change.force,ContinuousLinearMap.comp_apply,G,normalResponse,mul_add]


end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
