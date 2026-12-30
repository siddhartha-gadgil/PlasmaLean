/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumOblique

/-! # A strictly negative stress divergence in every nonempty cap -/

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


namespace Tritium
open Velocity LaunchStress

theorem negative_div {A : Space → Space} {n : Space} {D : ℝ} {θ : Space → ℝ}
    (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) (y : Continuous θ)
    (z : ∀ x, ¬ 0 < θ x → A x = 0)
    (p : ∀ x, 0 ≤ ⟪A x,n⟫) (g : ∀ x, 0 < θ x → 0 < ⟪A x,n⟫)
    (m : ∃ x, D < ⟪x,n⟫ ∧ 0 < θ x) :
    ∃ x, D < ⟪x,n⟫ ∧ 0 < θ x ∧ fieldDiv A x < 0 := by
  obtain ⟨x,a,b⟩ := m
  obtain ⟨D',u,v⟩ := exists_between a
  have j : ∃ z, 0 ≤ Plane.level n D' z ∧ fieldDiv A z < 0 := by
    by_contra! h
    refine Plane.obstruct (D:=D') (j:=0) contDiff_const HasCompactSupport.zero ?_ (fun _ _ => c.contDiffAt)
      k (fun x _ => p x) ?_ y ⟨x,sub_pos.mpr v,b⟩ (fun x _ s => g x s)
    · intro x
      change RelBackground.traceMap (fderiv ℝ (0 : Space → Space) x) = 0
      simp
    filter_upwards with x i
    simpa only [Pi.zero_apply,inner_zero_right,add_zero] using h x i
  obtain ⟨w,d,r⟩ := j
  have t : D < ⟪w,n⟫ := u.trans_le (sub_nonneg.mp d)
  have l : Continuous (fieldDiv A) :=
    RelBackground.traceMap.continuous.comp (contDiff_one_iff_fderiv.mp c).2

  by_contra! h
  have e : A =ᶠ[𝓝 w] (0:Space → Space) := by
    have e₁ : Continuous (fun z => ⟪z,n⟫) := continuous_id.inner continuous_const
    filter_upwards [e₁.continuousAt.eventually (lt_mem_nhds t),
      l.continuousAt.eventually (gt_mem_nhds r)] with x f i
    exact z x (fun o => (h x f o).not_gt i)
  change RelBackground.traceMap (fderiv ℝ A w) < 0 at r
  rw [e.fderiv_eq,fderiv_zero,Pi.zero_apply,map_zero] at r
  exact lt_irrefl _ r

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {n u₁ E : Space} {r D₀ : ℝ}

theorem in_cap (h : 0 < ε) (hn : ‖n‖ = 1) (hu : ‖u₁‖ = 1)
    (m : 0 < r) (j : E = r • (n + (1/4:ℝ) • u₁))
    (k : ∃ z, D₀ < ⟪z,n⟫ ∧ 0 < gasFraction v w Λ z) :
    ∃ z, D₀ < ⟪z,n⟫ ∧ 0 < gasFraction v w Λ z ∧ fieldDiv (tensorRow d E) z < 0 := by
  obtain ⟨a,b⟩ := regular_tensor d E
  obtain ⟨_,_,g⟩ := plane_region v d.length
  exact negative_div a b (smooth_fraction g d.width).continuous (empty d E)
    (row_nonneg d h hn hu m j) (fun _ => row_positive d h hn hu m j) k

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
