/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalScenarios

/-! # Conserved species currents tested by bounded spatial windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample

variable {R M L D t e : ℝ}

/-- The weighted number flux, with normalized speed. -/
def motion (wt : Fin 6 → ℝ) (u : Cell) : Space :=
  readE (Discrepancy.Exterior.cellFlow masses wt u)

theorem read_weight (wt : Fin 6 → ℝ) (y : Species.Momentum) :
    readE (Species.weight masses wt y) = wt y.1 • Average.V (masses y.1) y.2 := by
  rw [Species.weight,map_smul]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem motion_zero (wt : Fin 6 → ℝ) : motion wt 0 = 0 := by
  rw [motion,Discrepancy.Exterior.cellFlow]
  suffices (∫ p : Species.Momentum, (0 : Cell) p • Species.weight masses wt p ∂Species.μ) = 0 by
    rw [this,map_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_smul]
  rfl

theorem motion_bound {u : Cell} (hu : ∀ᵐ y ∂Species.μ, 0 ≤ u y) :
    ‖motion carrierWeight u‖ ≤ carriers u := by
  rw [motion,Discrepancy.Exterior.cellFlow,
    ← readE.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _)]
  refine norm_integral_le_of_norm_le (carrier_int u) ?_
  filter_upwards [hu] with y hy
  rw [map_smul,read_weight,norm_smul,norm_smul,Real.norm_of_nonneg hy,
    Real.norm_of_nonneg (show 0 ≤ carrierWeight y.1 from abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (Average.V_bound (masses_pos y.1) y.2)) hy

theorem window_constant {x : Space} (hx : x ∈ closedBall (0:Space) R) :
    (Spatial.bump R : Space → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  have h : dist x 0 < (Spatial.bump R).rIn :=
    (mem_closedBall.mp hx).trans_lt ((le_abs_self R).trans_lt (lt_add_one _))
  filter_upwards [closedBall_mem_nhds_of_mem h] with y hy
  exact (Spatial.bump R).one_of_mem_closedBall hy

theorem motion_stream (wt : Fin 6 → ℝ) {ψ : Space → ℝ} (sm : ContDiff ℝ ∞ ψ)
    (ht : t ∈ Icc (0:ℝ) 10) (x : Space) (X : Transport.Values) (v : Cell)
    (off : ∀ᵐ y ∂Species.μ, y.2 ∉ ball (0:Space) D → v y = 0)
    (outside : x ∉ closedBall 0 R → v = 0) :
    integralTest (Transport.streaming masses (charges e)
      (absoluteProbe wt D ((Spatial.bump R : Space → ℝ) * ψ)) t x X) v =
        fderiv ℝ ψ x (motion wt v) := by
  by_cases hx : x ∈ closedBall 0 R
  · have eq : (Spatial.bump R : Space → ℝ) * ψ =ᶠ[𝓝 x] ψ := by
      filter_upwards [window_constant hx] with z hz
      rw [Pi.mul_apply,hz,one_mul]
    let A := (fderiv ℝ ψ x).comp readE
    change _ = A (∫ y : Species.Momentum, v y • Species.weight masses wt y ∂Species.μ)
    rw [← A.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _)]
    apply integral_congr_ae
    filter_upwards [off] with y h
    simp only [A,ContinuousLinearMap.comp_apply,map_smul,read_weight,smul_eq_mul]
    by_cases d : y.2 ∈ ball (0:Space) D
    · have l := Spatial.select_stream (a:=((Spatial.bump R : Space → ℝ) * ψ)) (i:=y.1) (m:=masses) (q:=charges e) (X:=X)
        ((Spatial.bump R).contDiff.mul sm)
        (show ContDiff ℝ ∞ (fun _ : Space => wt y.1) from contDiff_const) ht x d
      change v y * Transport.streaming masses (charges e)
        (Spatial.select D y.1 ((Spatial.bump R : Space → ℝ) * ψ)
          (fun _ => wt y.1)) t x X (y.1,y.2) = _
      rw [l,eq.fderiv_eq]
      simp
    rw [h d,zero_mul,zero_mul]
  rw [outside hx,motion_zero,map_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p hp
  rw [hp,Pi.zero_apply,zero_mul]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
