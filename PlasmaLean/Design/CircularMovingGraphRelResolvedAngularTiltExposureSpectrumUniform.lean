/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumSignal

/-! # A single near-launch approximation, unrestricted in four species -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

/-- The profile is evaluated at the actual exposures, including rates
comparable to or much larger than the inverse observation time. The time
threshold is chosen before the six rates and before the measured solution. -/
theorem bounded (R : ℝ) (p : 0 < δ) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖normalizedChange d t -
        ((atTime α t).signal d₀ + pulseSlope d₀.profile.data α 0)‖ ≤ δ := by
  by_contra! bad
  let v (n : ℕ) := ((n:ℝ)+1)⁻¹
  have q : ∀ n, v n ∈ Ioc (0:ℝ) 1 := fun n =>
    ⟨by unfold v; positivity,inv_le_one_of_one_le₀ (by norm_num)⟩
  have u : Tendsto v atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose α hp hl hr d r t pt b using fun n => bad (v n) (q n)
  have lt : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun n => (pt n).1.le) (fun n => (pt n).2)
  let y := fun n => (t n)⁻¹
  have j : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lt,Eventually.of_forall fun n => (pt n).1⟩)
  obtain ⟨a,φ,_,h,k⟩ := subsequence d₀ R y α (fun n => inv_pos.mpr (pt n).1) hp hl hr j
  obtain ⟨n,m,o⟩ := ((k _ (half_pos p)).and <|
    (Metric.tendsto_nhds.mp (h.signal_limit d₀)) _ (half_pos p)).exists
  have z := m (d (φ n)) (r (φ n))
  simp only [Function.comp_apply,y,inv_inv,dist_eq_norm] at z o
  apply (b (φ n)).not_ge
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add z ?_).trans
    (add_halves δ).le)
  rw [add_sub_add_right_eq_sub,norm_sub_rev]
  exact o.le

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
