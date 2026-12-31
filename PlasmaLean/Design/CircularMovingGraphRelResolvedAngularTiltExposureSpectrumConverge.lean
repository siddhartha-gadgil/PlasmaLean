/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumLimit

/-! # Convergence of the first harmonic through infinite exposure -/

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

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem Path.actual (h : a.Path R y α) (n : ℕ) (i : Fin 6) :
    (atTime (α n) (y n)⁻¹).k i = α n i/y n := by
  simp [atTime,Spectrum.finite,← div_eq_mul_inv,max_eq_right
    (div_nonneg (h.pos n i) (h.py n).le)]

theorem Path.multiplier_limit (h : a.Path R y α) (p : 0 < s) (z : Species.Momentum) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).multiplier s z) atTop
      (𝓝 (a.multiplier s z)) := by
  have j (n : ℕ) : z.1 ∉ (atTime (α n) (y n)⁻¹).lost := by simp [atTime,Spectrum.finite]
  by_cases e : ‖z.2‖ = 0
  · simp [multiplier,e]
  simp only [multiplier,j,e,or_false,ite_false,max_eq_right p.le,h.actual]
  by_cases l : z.1 ∈ a.lost
  · rw [ite_eq_left l]
    have k : 0 < ‖z.2‖ := lt_of_le_of_ne' (norm_nonneg _) e
    have w := Real.tendsto_exp_atBot.comp
      ((h.diverge z.1 l).const_mul_atTop_of_neg (show -(2/‖z.2‖^3)*s < 0 by
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) p))
    apply w.congr'
    filter_upwards with n
    dsimp only [Function.comp_apply]
    congr 1
    ring
  rw [ite_eq_right l]
  exact ((((h.finite _ l).const_mul 2).div_const _).neg.mul_const _).rexp

theorem Path.driver_limit (h : a.Path R y α) (p : 0 < t) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).driver d₀ t) atTop
      (𝓝 (a.driver d₀ t)) := by
  refine Metric.tendsto_nhds.mpr fun δ q => ?_
  filter_upwards [h.driver_close d₀ (half_pos q) p p] with n i
  have j : (1 : Fin 6) ∉ (atTime (α n) (y n)⁻¹).lost := by simp [atTime,Spectrum.finite]
  rw [driver,ite_eq_right j,h.actual]
  exact (i t ⟨le_rfl,le_rfl⟩).trans_lt (half_lt_self q)

theorem Path.kernel_limit (h : a.Path R y α) (p : 0 < s) (m : 0 < t) :
    Tendsto (fun n => (atTime (α n) (y n)⁻¹).kernel (chargeUnit ε) L s
      ((atTime (α n) (y n)⁻¹).driver d₀ t)) atTop
      (𝓝 (a.kernel (chargeUnit ε) L s (a.driver d₀ t))) :=
  (current _ _).continuous.continuousAt.tendsto.comp
    (joint_limit _ _ (h.multiplier_limit p) (h.driver_limit d₀ m))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
