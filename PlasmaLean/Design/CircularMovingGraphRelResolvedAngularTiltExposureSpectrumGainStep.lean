/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGainGap

/-! # Uniform multiplicative separation of detector levels -/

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

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


def factor (d₀ : BalancedPulse b W S w Λ L F hi rate) (j : ℝ) :=
  1 + (j/2 / Relaxation.ceiling d₀)^2

theorem factor_gt (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < j) :
    1 < factor d₀ j :=
  lt_add_of_pos_right _ (pow_pos (div_pos (half_pos p) (Relaxation.ceiling_pos d₀)) _)

theorem Rise.step (w : Rise d₀ P a U j) (m : Visible (current₀ d₀) P)
    (u : ‖P‖ ≤ 1) (r : 0 < j) (k : 1 < a)
    (p : 0 ≤ s) (q : 0 ≤ t) (l : s+t ≤ U) :
    factor d₀ j * energyRate ‖P (Relaxation.profile d₀.profile.data s t)‖ ≤
      energyRate ‖P (Relaxation.profile d₀.profile.data (s*a) (t*a))‖ := by
  let A := Relaxation.profile d₀.profile.data s t
  let B := Relaxation.profile d₀.profile.data (s*a) (t*a)
  have g := profile_upper d₀ m u p q
  have h := Relaxation.ceiling_pos d₀
  have x : ‖P A‖ ≤ Relaxation.ceiling d₀ * (s+t) :=
    g.trans (mul_le_mul_of_nonneg_left (min_le_right ..) h.le)
  obtain ⟨v,z⟩ := w.gap m k p q l
  have i := m.pair (profile_along d₀ p q) v
  have b := div_pos (half_pos r) h
  have o : j/2 / Relaxation.ceiling d₀ * ‖P A‖ ≤ ‖P (B-A)‖ := by
    refine (mul_le_mul_of_nonneg_left x b.le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
    exact z
  have w := pow_le_pow_left₀ (mul_nonneg b.le (norm_nonneg _)) o 2
  rw [mul_pow] at w
  have n := norm_add_sq_real (P A) (P (B-A))
  rw [← map_add,add_sub_cancel] at n
  change factor d₀ j * energyRate ‖P A‖ ≤ energyRate ‖P B‖
  rw [energyRate,energyRate,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ unit_pos.le
  unfold factor
  change 0 ≤ ⟪P A, P (B-A)⟫ at i
  linarith only [n,w,i]

theorem Rise.growth (w : Rise d₀ P a U j) (m : Visible (current₀ d₀) P)
    (u : ‖P‖ ≤ 1) (r : 0 < j) (k : 1 < a) (l : g ≤ factor d₀ j)
    (p : ∀ i, 0 ≤ α i) (v : 0 < intensity α)
    (h : t ∈ Ioc (0:ℝ) (U/intensity α)) :
    g * energyRay d₀ α P t ≤ energyRay d₀ α P (a*t) := by
  have o := w.step m u r k (mul_nonneg (p 0) h.1.le) (mul_nonneg (p 2) h.1.le)
    (by rw [← add_mul];exact (le_div_iff₀' v).mp h.2)
  refine (mul_le_mul_of_nonneg_right l (ray_pos m p v h.1).le).trans ?_
  rw [mul_assoc,mul_assoc,mul_comm t a] at o
  exact o

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
