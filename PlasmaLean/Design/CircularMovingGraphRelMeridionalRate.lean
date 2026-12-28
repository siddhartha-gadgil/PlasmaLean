/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalWidths

/-! # A time slice bound independent of patch width and location -/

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
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


def absoluteCeiling (ε : ℝ) (par : Parameters) (N L : ℝ) :=
  |ε * electricUnit ε * densityCap ε par N L|

theorem observation_eq (he : 0 < ε) (t : ℝ) (x : Space) :
    observation r t x = ε * electricUnit ε * |density r t x 1| := by
  simp only [observation,density_restore r he,Spatial.back,inv_smul_smul₀ light_pos.ne',
    PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos he,abs_of_pos (electric_pos he)]

theorem observation_meas (he : 0 < ε) : Measurable (Function.uncurry (observation r)) := by
  change Measurable (fun y : ℝ × Space => observation r y.1 y.2)
  simp_rw [observation_eq r he]
  exact (measurable_const (a := ε * electricUnit ε)).mul (((PiLp.continuous_apply 2 _ 1).measurable.comp
    (density_meas r)).norm)

theorem observation_le (he : 0 < ε) (t : ℝ) (x : Space) :
    observation r t x ≤ absoluteCeiling ε par N L := by
  rw [observation_eq r he,← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ 1).trans (density_le r t x))
    (mul_pos he (electric_pos he)).le).trans (le_abs_self _)

def patchRate (R z u : ℝ) (p : Space) (t : ℝ) :=
  (2*u)⁻¹ * ∫ x in Transit.patch R z u, observation r t (x+p)

def rateBound (ε : ℝ) (par : Parameters) (N L R : ℝ) :=
  absoluteCeiling ε par N L * Flux.area R

theorem rateBound_nonneg : 0 ≤ rateBound ε par N L R :=
  mul_nonneg (abs_nonneg _) (Flux.area_pos _)

theorem rate_range (he : 0 < ε) (R z : ℝ) {u : ℝ} (p : Space) (t : ℝ) (pu : 0 < u) :
    patchRate r R z u p t ∈ Icc 0 (rateBound ε par N L R) := by
  have b : 0 ≤ absoluteCeiling ε par N L := abs_nonneg _
  unfold patchRate
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _),?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2*u)]
  have m := (patch_compact R z u).measure_lt_top (μ := volume)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const m (C:=absoluteCeiling ε par N L)
    (fun x _ => ?_)).trans ?_
  · rw [Real.norm_of_nonneg (show 0 ≤ observation r t (x+p) from abs_nonneg _)]
    exact observation_le r he _ _
  refine (mul_le_mul_of_nonneg_left (Flux.width_bound R z pu.le) b).trans ?_
  have a := Flux.area_pos R
  unfold rateBound
  linarith only [mul_nonneg b (mul_nonneg a pu.le)]
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
