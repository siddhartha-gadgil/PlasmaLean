/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFactor

/-! # The tritium correction to the velocity-weighted stress row -/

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

def packetRow (s t : ℝ) (e : Space) :=
  Velocity.moment (a.seedAt d₀ s) (a.label t e)

theorem packet_smooth (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (a.packetRow d₀ s t e) :=
  Tritium.moment_regular (a.seed_test d₀ h) (a.label_cont t e)

theorem packet_bound (h : 0 ≤ s) (t : ℝ) (n : ‖e‖ = 1) (z : Space) :
    1000000 * ‖a.packetRow d₀ s t e z‖ ≤ 6 * total d₀ z := by
  have i := a.seed_test d₀ h
  have j : Integrable (fun p => a.seedAt d₀ s (z,p) • a.label t e p) Species.μ := by
    have c : Continuous (fun p => a.seedAt d₀ s (z,p)) :=
      i.continuous.comp (continuous_const.prodMk continuous_id)
    have k : IsCompact (Prod.snd '' tsupport (a.seedAt d₀ s)) :=
      i.compact.isCompact.image continuous_snd
    refine (c.smul (a.label_cont t e)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro k ?_)
    intro p m
    have w : (z,p) ∉ tsupport (a.seedAt d₀ s) := fun k => m ⟨_,k,rfl⟩
    change a.seedAt d₀ s (z,p) • a.label t e p = 0
    rw [image_eq_zero_of_notMem_tsupport w,zero_smul]
  rw [packetRow,Velocity.moment,integral_prod _ j,integral_count,
    Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · refine le_trans ?_ (a.speed_limit d₀ h z)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine norm_integral_le_of_norm_le (speed_integrable i z) ?_
    filter_upwards with p
    have b := ((a.uniform_seed d₀ h).cap (z,1,p)).1
    rw [norm_smul,Real.norm_of_nonneg b]
    exact mul_le_mul_of_nonneg_left (a.label_bound t n p) b
  intro j _ m
  simp [label,Tritium.tag,unitRate,m]

def base : Spectrum := finite 0

theorem base_seed (s : ℝ) :
    base.seedAt d₀ s = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) := by
  simp [base,finite,seedAt,orbit_zero]

def correction (s t : ℝ) (e : Space) : Space → Space :=
  a.packetRow d₀ s t e - base.packetRow d₀ 0 0 e

theorem correction_smooth (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (a.correction d₀ s t e) :=
  (a.packet_smooth d₀ h t e).sub (base.packet_smooth d₀ le_rfl 0 e)

theorem correction_bound (h : 0 ≤ s) (t : ℝ) (n : ‖e‖ = 1) (z : Space) :
    ‖a.correction d₀ s t e z‖ ≤ 0.000012 * total d₀ z := by
  rw [correction,Pi.sub_apply]
  refine (norm_sub_le ..).trans ?_
  linarith only [a.packet_bound d₀ h t n z,base.packet_bound d₀ le_rfl 0 n z]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
