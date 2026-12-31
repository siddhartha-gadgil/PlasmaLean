/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRefit

/-! # Velocity removes the angular singularity in the propagated current -/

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
namespace Moment

/-- Uniform decay even when momenta tend to zero faster than the time
scale. At low momentum it is the velocity that controls the product. -/
theorem masked_small (q : ℝ) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Icc (0:ℝ) c, ∀ i y, ‖masked q i s y‖ ≤ η := by
  let f : Space → Fin 6 → Space := fun z i => base q (i,z)
  have j : Continuous f :=
    continuous_pi fun _ => (base_cont q).comp (continuous_const.prodMk continuous_id)
  have j₀ : f 0 = 0 := funext (base_zero q)
  obtain ⟨r,pr,k⟩ := Metric.continuousAt_iff.mp (j.continuousAt (x:=0)) η p
  let B := ‖charges q‖+1
  have b : 0 < B := by unfold B; positivity
  have w : 0 < 2/r^3 := by positivity
  refine ⟨η/B/(2/r^3),by positivity,?_⟩
  intro s hs i y
  rcases lt_or_ge ‖y.2‖ r with h|h
  · have a := k (x:=y.2) (by rwa [dist_zero_right])
    rw [j₀,dist_zero_right] at a
    exact (masked_le q i hs.1 y).trans ((norm_le_pi_norm (f y.2) y.1).trans a.le)
  have a : 0 ≤ 2/‖y.2‖^3 := by positivity
  have l : 0 ≤ lost s ‖y.2‖ :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) hs.1))
  have m := Real.add_one_le_exp (-(2/‖y.2‖^3)*s)
  have x : lost s ‖y.2‖ ≤ η/B := calc
    _ ≤ (2/‖y.2‖^3)*s := by unfold Relaxation.lost; linarith
    _ ≤ (2/r^3)*s := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ pr.le h 3)) hs.1
    _ ≤ _ := (mul_comm ..).trans_le ((le_div_iff₀ w).mp hs.2)
  have e : |unitRate i y.1| ≤ 1 := by unfold unitRate; split <;> simp
  have g : ‖base q y‖ ≤ B := by
    rw [← Species.electric_norm,show Species.electric (base q y) = _ from base_eq q y]
    exact (Species.weight_norm _ _ masses_pos _).trans (le_add_of_nonneg_right zero_le_one)
  rw [masked,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg l]
  exact (mul_le_mul ((mul_le_of_le_one_left l e).trans x) g (norm_nonneg _)
    (div_pos p b).le).trans_eq (div_mul_cancel₀ _ b.ne')

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
