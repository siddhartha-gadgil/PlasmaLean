/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationSecant

/-! # Monotone decrease of the secant response from its initial tangent -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}

theorem secant_along (p : 0 ≤ x₁) (q : 0 ≤ x₂) (i : 0 ≤ t) :
    Along (current₀ d) (secant d.profile.data x₁ x₂ t) :=
  (profile_along d (mul_nonneg i p) (mul_nonneg i q)).smul (inv_nonneg.mpr i)

theorem secant_gap (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) (m : 0 < s) (n : s < t) :
    Bright (current₀ d) P (secant d.profile.data x₁ x₂ s - secant d.profile.data x₁ x₂ t) := by
  simp only [secant,profile,smul_add,add_sub_add_comm]
  rcases p.eq_or_lt with e|e
  · rw [← e]
    simp only [mul_zero,average_zero,smul_zero,sub_self,zero_add]
    exact average_ratio d h (.inr rfl) (show 0 < x₂ by linarith) m n
  apply (average_ratio d h (.inl rfl) e m n).add h
  rcases q.eq_or_lt with f|f
  · rw [← f]
    simp only [mul_zero,average_zero,smul_zero,sub_self]
    exact along_zero _
  exact (average_ratio d h (.inr rfl) f m n).1

theorem secant_decreases (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    StrictAntiOn (fun t => ‖P (secant d.profile.data x₁ x₂ t)‖) (Ioi (0:ℝ)) := by
  intro s m t _ n
  exact h.norm_lt (secant_along d p q (le_of_lt (lt_trans m n)))
    (secant_gap d h p q k m n)

theorem secant_below (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) (m : 0 < t) :
    ‖P (secant d.profile.data x₁ x₂ t)‖ < ‖P (tangent d.profile.data x₁ x₂)‖ := by
  have j := secant_decreases d h p q k
  refine lt_of_lt_of_le (j (half_pos m) m (half_lt_self m)) ?_
  apply ge_of_tendsto (P.continuous.continuousAt.tendsto.comp
    (secant_zero d.profile.data p q)).norm
  filter_upwards [Ioo_mem_nhdsGT (half_pos m)] with s u
  exact (j u.1 (half_pos m) u.2).le

theorem tangent_pos (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    0 < ‖P (tangent d.profile.data x₁ x₂)‖ :=
  lt_of_le_of_lt (norm_nonneg _) (secant_below d h p q k zero_lt_one)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
