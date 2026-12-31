/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightTotal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumAveraged

/-! # Kinetic second moments at a fixed physical launch -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (d : Loaded b W S w Λ)
def total (_d : Loaded b W S w Λ) (z : Space) :=
  let Y := J.state w Λ (S (w/Λ))
  Y.pressure z + thirdTrace (Y.stress z)

theorem tritium_trace (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    1000000 * (∫ p, launch x (chargeUnit ε) Y (z,1,p) * speedSq p) ≤ 3 * total d z := by
  intro Y
  let g := d.profile.data.seed z
  have a : (fun y => launch x (chargeUnit ε) Y (z,y)) = g.val :=
    (d.profile.data.prepared z).profile.symm
  have r : ∀ e, particleRow g.val e = Y.pressure z • e + Y.stress z e := by
    rw [← a]
    exact fun e => (congrFun (Release.pRow_eq (d:=d) e) z).symm
  have j : Integrable (fun y => g.val y * Setup.traceWeight y) Species.μ := by
    simp_rw [Setup.traceWeight,Finset.mul_sum]
    exact integrable_finsetSum _ (fun i _ => paired_integrable g (frame i) (frame i))
  have b (i : Fin 6) (p : Space) : 0 ≤ g.val (i,p) * Setup.traceWeight (i,p) :=
    mul_nonneg (g.nonneg _) (trace_nonneg _)
  change _ ≤ 3 * (Y.pressure z + thirdTrace (Y.stress z))
  rw [← trace_identity r,Setup.trace_moment,integral_prod _ j,integral_count]
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => integral_nonneg (b i))
    (Finset.mem_univ (1:Fin 6)))
  rw [← integral_const_mul]
  have k := Measure.ae_count_iff.mp j.prod_right_ae 1
  have h (p : Space) : 1000000 * (launch x (chargeUnit ε) Y (z,1,p) * speedSq p) ≤
      g.val (1,p) * Setup.traceWeight (1,p) := by
    rw [congrFun a (1,p),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (speed_trace p) (g.nonneg _)
  exact integral_mono_of_nonneg (ae_of_all _ (fun p =>
    mul_nonneg (by norm_num) (mul_nonneg (d.initial.cap (z,1,p)).1 (speedSq_nonneg _))))
    k (ae_of_all _ h)

theorem resting_speed (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    (∫ p, resting d (z,1,p) * speedSq p) =
      ∫ p, launch x (chargeUnit ε) Y (z,1,p) * speedSq p := by
  intro Y
  let f := fun p => launch x (chargeUnit ε) Y (z,1,p)
  have h (p : Space) : resting d (z,1,p) = (quarter f p + 3*quarter (quarter f) p)/4 :=
    scalar_mean (launch_split x _ _ z 1) (Tritium.even_T x _ _ z) p
  have i : Integrable (fun p => f p * speedSq p) :=
    speed_integrable (launch_test d.profile.data) z
  obtain ⟨j,k⟩ := quarter_speed i
  obtain ⟨u,m⟩ := quarter_speed j
  simp_rw [h,div_mul_eq_mul_div,add_mul,mul_assoc]
  rw [integral_div,integral_add j (u.const_mul 3),integral_const_mul,m,k]
  change _ = ∫ p, f p * speedSq p
  ring

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
