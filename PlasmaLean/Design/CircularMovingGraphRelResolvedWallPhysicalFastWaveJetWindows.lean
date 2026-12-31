/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInterior

/-! # Relative precision on arbitrary interior subwindows -/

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

theorem project_bound (D : Set Space) (e : Space)
    {A B : MaxwellGroup.State} (p : 0 ≤ η)
    (g : MeasurableSet D)
    (f : ∀ᵐ z, z ∈ D → ‖⟪e,readE (A z)⟫‖ ≤ η * ‖⟪e,readE (B z)⟫‖) :
    ‖Sensor.probe D e A‖ ≤ η * ‖Sensor.probe D e B‖ := by
  rw [← Real.norm_of_nonneg p,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Sensor.probe_ae D e A,Sensor.probe_ae D e B,
    Lp.coeFn_smul η (Sensor.probe D e B),(ae_restrict_iff' g).mpr f] with y i j k h
  rw [i,k,Pi.smul_apply,j,norm_smul,Real.norm_of_nonneg p]
  exact h

theorem average_bound (d : Loaded b W S w Λ) (i : Fin 6) (D : Set Space) (e : Space)
    (q : 0 < s)
    (f : ∀ t ∈ Ioc (0:ℝ) s,
      ‖Sensor.probe D e (t⁻¹ • Relaxation.response d.profile.data i t +
        scatter d.profile.data i)‖ ≤ η/2 * ‖Sensor.probe D e (scatter d.profile.data i)‖) :
    ‖Sensor.probe D e (s⁻¹ • Relaxation.average d.profile.data i s -
      Relaxation.slope d.profile.data i)‖ ≤
      η * ‖Sensor.probe D e (Relaxation.slope d.profile.data i)‖ := by
  let P := Sensor.probe D e
  let B := scatter d.profile.data i
  let A := fun z : ℝ => s⁻¹ • Relaxation.response d.profile.data i (s*z)
  have j : IntervalIntegrable A volume 0 1 :=
    (interval d.profile.data i q.le zero_le_one).smul s⁻¹
  have k : IntervalIntegrable (fun z : ℝ => z • B) volume 0 1 :=
    (continuous_id'.smul continuous_const).intervalIntegrable ..
  have u : s⁻¹ • Relaxation.average d.profile.data i s - Relaxation.slope d.profile.data i =
      ∫ z : ℝ in 0..1, A z + z • B := by
    rw [intervalIntegral.integral_add j k,intervalIntegral.integral_smul_const]
    unfold A Relaxation.average Relaxation.slope B
    rw [intervalIntegral.integral_smul,integral_id]
    norm_num
  rw [u,← P.intervalIntegral_comp_comm (j.add k)]
  have v : ∀ z ∈ Ι (0:ℝ) 1,
      ‖P (A z + z • B)‖ ≤ η/2 * ‖P B‖ := by
    rw [uIoc_of_le zero_le_one]
    intro z h
    have w : s*z ∈ Ioc (0:ℝ) s :=
      ⟨mul_pos q h.1,mul_le_of_le_one_right q.le h.2⟩
    have a : A z + z • B = z • ((s*z)⁻¹ • Relaxation.response d.profile.data i (s*z) + B) := by
      rw [smul_add,smul_smul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ h.1.ne',one_mul]
    rw [a,map_smul,norm_smul,Real.norm_of_nonneg h.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (f _ w)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const v).trans_eq ?_
  simp only [P,B,Relaxation.slope,map_smul,map_neg,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),norm_neg,sub_zero,abs_one]
  ring

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
