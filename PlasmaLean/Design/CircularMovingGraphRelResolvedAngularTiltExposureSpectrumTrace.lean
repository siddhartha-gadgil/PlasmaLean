/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumEnergy
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupTraceHeat
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlanePositive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialPressure

/-! # An explicit tritium speed budget from the pressure trace -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

def speedSq (p : Space) := ‖Average.V (masses 1) p‖^2

theorem speedSq_nonneg (p : Space) : 0 ≤ speedSq p := sq_nonneg _

theorem trace_identity_speed (y : Species.Momentum) :
    Setup.traceWeight y = Collision.H (masses y.1) y.2 * ‖Average.V (masses y.1) y.2‖^2 := by
  have u := masses_pos y.1
  have m : 0 < Collision.H (masses y.1) y.2 := by unfold Collision.H; positivity
  have e : Setup.traceWeight y = ⟪y.2,Rel.Profile.speedVector (masses y.1) y.2⟫ := by
    rw [← frame.sum_inner_mul_inner y.2]
    exact Finset.sum_congr rfl fun i _ => by simp only [stressTest,real_inner_comm y.2 (frame i)]
  have t : Rel.Profile.speedVector (masses y.1) y.2 = Average.V (masses y.1) y.2 := by
    simp [Rel.Profile.speedVector,shellK,Average.V,Collision.H]
  rw [e,t,Average.V,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  field_simp

theorem trace_nonneg (y : Species.Momentum) : 0 ≤ Setup.traceWeight y := by
  rw [trace_identity_speed]
  unfold Collision.H
  positivity

theorem speed_trace (p : Space) : 1000000 * speedSq p ≤ Setup.traceWeight (1,p) := by
  rw [trace_identity_speed]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : (1000000:ℝ) ≤ masses 1 := by
    change (1000000:ℝ) ≤ Collision.T
    norm_num [Collision.T,restEnergy,Bosch.Tm]
  unfold Collision.H
  change _ ≤ √((masses 1)^2+‖p‖^2)
  exact h.trans (le_trans (le_abs_self _) (Real.le_sqrt_of_sq_le
    (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))))

def total (_d₀ : BalancedPulse b W S w Λ L F hi rate) (z : Space) :=
  let Y := J.state w Λ (S (w/Λ))
  Y.pressure z + thirdTrace (Y.stress z)

theorem tritium_trace (z : Space) :
    let Y := J.state w Λ (S (w/Λ))
    1000000 * (∫ p, launch x (chargeUnit ε) Y (z,1,p) * speedSq p) ≤ 3 * total d₀ z := by
  intro Y
  let g := d₀.profile.data.seed z
  have a : (fun y => launch x (chargeUnit ε) Y (z,y)) = g.val :=
    (d₀.profile.data.prepared z).profile.symm
  have r : ∀ e, particleRow g.val e = Y.pressure z • e + Y.stress z e := by
    rw [← a]
    exact fun e => (congrFun (pRow_eq d₀ e) z).symm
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
    mul_nonneg (by norm_num) (mul_nonneg (d₀.initial.cap (z,1,p)).1 (speedSq_nonneg _))))
    k (ae_of_all _ h)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
