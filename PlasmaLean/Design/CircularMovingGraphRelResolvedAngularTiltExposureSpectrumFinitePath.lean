/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumExposure

/-! # Uniform continuity in the finite exposure parameter -/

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


theorem path_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate) (l : 0 ≤ U)
    (p : 0 < η) :
    ∃ δ > (0:ℝ), ∀ t ≥ (0:ℝ), |t-U| ≤ δ → ∀ x ∈ Icc (0:ℝ) 1,
      ‖path d₀ t x - path d₀ U x‖ ≤ η := by
  let D := Icc 0 (U+1) ×ˢ Icc (0:ℝ) 1
  have g : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have u := g.uniformContinuousOn_of_continuous
    ((path_cont d₀).mono (fun _ h => ⟨h.1.1,h.2⟩))
  obtain ⟨δ,b,f⟩ := Metric.uniformContinuousOn_iff.mp u _ p
  refine ⟨min 1 (δ/2),by positivity,?_⟩
  intro t h m x j
  have k : t ≤ U+1 := by linarith only [(abs_le.mp (m.trans (min_le_left ..))).2]
  have w : dist (t,x) (U,x) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,dist_self]
    exact max_lt ((m.trans (min_le_right ..)).trans_lt (half_lt_self b)) b
  rw [← dist_eq_norm]
  exact (f (t,x) ⟨⟨h,k⟩,j⟩ (U,x) ⟨⟨l,by linarith⟩,j⟩ w).le

theorem path_bound (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (l : 0 ≤ U) (i : t ∈ Icc (0:ℝ) 1) :
    ‖path d₀ U t‖ ≤ Relaxation.ceiling d₀ := by
  have j := sub_nonneg.mpr i.2
  rcases l.eq_or_lt with h|h
  · rw [← h,path_zero]
    simpa using tangent_bound d₀ i.1 j
  have z := profile_upper d₀ (identity_visible d₀) ContinuousLinearMap.norm_id_le
    (mul_nonneg l i.1) (mul_nonneg l j)
  rw [ContinuousLinearMap.id_apply,← mul_add,add_sub_cancel,mul_one] at z
  rw [path_pos d₀ _ h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr
    (le_min zero_le_one l)),inv_mul_eq_div]
  exact (div_le_iff₀ (lt_min zero_lt_one h)).mpr z

theorem path_split (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (v : intensity α = R) (o : 0 < R) (q : 0 < t) :
    path d₀ (R*t) (α 0/R) =
      (min 1 (R*t))⁻¹ • Relaxation.profile d₀.profile.data (α 0*t) (α 2*t) := by
  have f : R*t*(α 0/R) = α 0*t := by field_simp
  have k : R*t*(1-α 0/R) = α 2*t := by
    rw [mul_sub,mul_one,f,← sub_mul]
    unfold Relaxation.intensity at v
    rw [← v,add_sub_cancel_left]
  rw [path_pos d₀ _ (mul_pos o q),f,k]

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
