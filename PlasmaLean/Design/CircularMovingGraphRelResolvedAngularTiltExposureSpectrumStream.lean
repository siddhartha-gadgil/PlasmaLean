/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumRow

/-! # Damped current as a divergence on the cold rim -/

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

variable (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem packet_div (h : 0 ≤ s) (t : ℝ) (q : ℝ) (e z : Space) :
    q * fieldDiv (a.packetRow d₀ s t e) z =
      ∫ p : Space, a.multiplier t (1,p) *
        Angular.derivative (a.seedAt d₀ s) (z,1,p) (streamRow q e (1,p),0) := by
  have c : Continuous (fun p => (a.label t e p,(0:Space))) :=
    (a.label_cont _ _).prodMk continuous_const
  have i := a.seed_test d₀ h
  rw [packetRow,moment_div i (a.label_cont t e),
    integral_prod _ (partial_integrable i z c),integral_count,
    Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1),← integral_const_mul]
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← smul_eq_mul,← map_smul,← smul_eq_mul,← map_smul]
    congr 1
    rw [Prod.smul_mk,Prod.smul_mk,smul_zero,smul_zero,label_formula]
    simp [streamRow,mobility,charges,smul_smul,mul_left_comm]
  intro j _ m
  simp [label,Tritium.tag,unitRate,m,show ((0:Space),(0:Space)) = 0 from rfl]

theorem packet_stream (h : 0 ≤ s) (t q : ℝ) (z e : Space) (B : Space → Space) :
    (∫ p : Space, a.multiplier t (1,p) *
      (advect q 0 B (a.seedAt d₀ s) (z,1,p)*mobility q e (1,p))) =
      q * fieldDiv (a.packetRow d₀ s t e) z := by
  have i := a.seed_test d₀ h
  have c : Continuous (fun p => (streamRow q e p,(0:Space))) :=
    (streamRow_cont _ _).prodMk continuous_const
  have g := Measure.ae_count_iff.mp (partial_integrable i z c).prod_right_ae 1
  have b := Measure.ae_count_iff.mp (turned_int i q z (B z) e).prod_right_ae 1
  have k : AEStronglyMeasurable (fun p : Space => a.multiplier t (1,p)) volume :=
    ((a.mask t).meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have m : ∀ᵐ p : Space, ‖a.multiplier t (1,p)‖ ≤ 1 := ae_of_all _
    (fun p => (Real.norm_eq_abs _).trans_le ((a.mask t).bd _))
  let f := fun p : Space => a.multiplier t (1,p)*turned (a.seedAt d₀ s) q z (B z) e (1,p)
  have o : (∫ p, f p) = 0 := by
    have j : (fun p => f (-p)) = fun p => -f p := by
      funext p
      simp only [f,multiplier,norm_neg,turned_flip i q z (B z) e p (a.seed_even d₀ s z),mul_neg]
    have r := congrArg (fun g : Space → ℝ => ∫ p, g p) j
    change (∫ p, f (-p)) = ∫ p, -f p at r
    rw [integral_neg_eq_self,integral_neg] at r
    linarith
  simp_rw [advection q z e B,mul_add]
  rw [integral_add (g.bdd_mul k m) (b.bdd_mul k m),packet_div a d₀ h]
  exact add_eq_left.mpr o

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
