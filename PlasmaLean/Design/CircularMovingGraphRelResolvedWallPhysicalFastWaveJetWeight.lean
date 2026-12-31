/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetAll

/-! # Uniform radial domination away from the cold edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Relaxation
namespace Interior
variable {D : Matched.Seed} {j y : Space} {m l a δ : ℝ}

/-- Difference between the unit multiplier and the finite-exposure
secant multiplier. The convention at momentum zero is immaterial. -/
def deficitWeight (s r : ℝ) := 1 - s⁻¹ * Relaxation.restore (lost s) r

theorem weight_measurable (s : ℝ) : Measurable (fun y : Space => deficitWeight s ‖y‖) := by
  unfold deficitWeight Relaxation.restore Relaxation.lost
  fun_prop

theorem weight_le {r : ℝ} (p : 0 < s) (h : 0 ≤ r) :
    ‖deficitWeight s r‖ ≤ 1 := by
  have l : 0 ≤ lost s r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) p.le))
  have k : Relaxation.restore (lost s) r ≤ s := by
    rcases h.eq_or_lt with i|i
    · simpa [Relaxation.restore,← i] using p.le
    have q := Real.add_one_le_exp (-(2/r^3)*s)
    have a : lost s r ≤ 2/r^3*s := by unfold Relaxation.lost; linarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a
      (by positivity : 0 ≤ r^3)) zero_le_two).trans_eq (by field_simp)
  have z : 0 ≤ Relaxation.restore (lost s) r := by unfold Relaxation.restore; positivity
  have u := (inv_mul_le_iff₀ p).mpr (k.trans_eq (mul_one s).symm)
  rw [deficitWeight,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr u)]
  exact sub_le_self _ (by positivity)

theorem weight_limit {r : ℝ} (h : 0 < r) :
    Tendsto (fun s : ℝ => deficitWeight s r) (𝓝[>] 0) (𝓝 0) := by
  have a : HasDerivAt (fun s : ℝ => lost s r) (2/r^3) 0 := by
    simpa [Relaxation.lost] using
      (((hasDerivAt_id' (0:ℝ)).const_mul (-(2/r^3))).exp.const_sub 1)
  have b := (hasDerivAt_iff_tendsto_slope_zero.mp a).mono_left (nhdsGT_le_nhdsNE _)
  have k := (b.mul_const (r^3/2)).const_sub 1
  rw [show 1 - 2/r^3*(r^3/2) = 0 by field_simp; ring] at k
  refine k.congr' (Eventually.of_forall fun s => ?_)
  simp only [deficitWeight,Relaxation.restore,zero_add,Relaxation.lost,mul_zero,Real.exp_zero,
    sub_self,sub_zero,smul_eq_mul]
  ring

theorem majorant (D : Matched.Seed) (m : ℝ) :
    ∃ f : Space → ℝ, Integrable f ∧ ∀ l ∈ Ioc (0:ℝ) 1, ∀ y,
      ‖radialTest D m l (Layer.axis 0) y‖ ≤ f y := by
  obtain ⟨R,b⟩ := D.packet.k.isCompact.isBounded.subset_closedBall (0:Space)
  obtain ⟨C,c⟩ := D.packet.k.exists_bound_of_continuous D.packet.c
  have u : Integrable (RelBackground.part (|R|+1)) :=
    Measure.ae_count_iff.mp (integrable_inverse R).prod_right_ae 0
  refine ⟨fun x => C * RelBackground.part (|R|+1) x,u.const_mul C,?_⟩
  intro l h y
  dsimp only
  rw [RelBackground.part]
  by_cases i : y ∈ ball (0:Space) (4 * (|R|+1))
  · rw [indicator_of_mem i]
    exact Onset.radial_bound (by simpa [Real.norm_eq_abs] using c (l⁻¹ • y))
  have g : D.packet.f (l⁻¹ • y) = 0 := by
    by_contra k
    have a := mem_closedBall_zero_iff.mp (b (subset_tsupport _ k))
    have e := mul_le_of_le_one_left (norm_nonneg (l⁻¹ • y)) h.2
    nth_rw 1 [← Real.norm_of_nonneg h.1.le] at e
    rw [← norm_smul,smul_inv_smul₀ h.1.ne'] at e
    exact i (mem_ball_zero_iff.mpr (by linarith [le_abs_self R,abs_nonneg R]))
  simp [indicator_of_notMem i,radialTest,g]

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
