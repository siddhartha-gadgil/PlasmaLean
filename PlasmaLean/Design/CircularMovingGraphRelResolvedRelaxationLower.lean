/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationUpper

/-! # A matching lower bound from two observations at unit exposure -/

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

theorem average_lower (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    ‖P (average d.profile.data i 1)‖ * min 1 s ≤ ‖P (average d.profile.data i s)‖ := by
  rcases lt_trichotomy 1 s with a|a|a
  · rw [min_eq_left a.le,mul_one]
    exact (h.norm_lt (average_along d r zero_le_one)
      (average_increase d h r zero_le_one a)).le
  · simp [← a]
  rw [min_eq_right a.le]
  rcases p.eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact norm_nonneg _
  have k := h.norm_lt
    ((average_along d r (mul_nonneg zero_le_one zero_le_one)).smul
      (inv_nonneg.mpr zero_le_one)) (average_ratio d h r zero_lt_one e a)
  rw [one_mul,inv_one,one_smul,mul_one,map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr p),inv_mul_eq_div] at k
  exact ((lt_div_iff₀ e).mp k).le

theorem min_add (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    min 1 (x₁+x₂) ≤ min 1 x₁ + min 1 x₂ := by
  rcases le_total 1 x₁ with e|e
  · rw [min_eq_left e]
    exact (min_le_left ..).trans (le_add_of_nonneg_right (le_min zero_le_one q))
  rcases le_total 1 x₂ with f|f
  · rw [min_eq_left f]
    exact (min_le_left ..).trans (le_add_of_nonneg_left (le_min zero_le_one p))
  rw [min_eq_right e,min_eq_right f]
  exact min_le_right ..

def Sees (d : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) (m : ℝ) :=
  ∀ i : Fin 6, i = 0 ∨ i = 2 → m ≤ ‖P (average d.profile.data i 1)‖

theorem profile_lower (h : Visible (current₀ d) P) {m : ℝ} (a : 0 < m) (g : Sees d P m)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    m/2 * min 1 (x₁+x₂) ≤ ‖P (profile d.profile.data x₁ x₂)‖ := by
  have j (i) (r : i = 0 ∨ i = 2) (s) (u : 0 ≤ s) :
      m * min 1 s ≤ ‖P (average d.profile.data i s)‖ :=
    (mul_le_mul_of_nonneg_right (g i r) (le_min zero_le_one u)).trans (average_lower d h r u)
  have w : m * min 1 x₁ ≤ ‖P (profile d.profile.data x₁ x₂)‖ := by
    refine (j 0 (.inl rfl) x₁ p).trans (h.norm_le (average_along d (.inl rfl) p) ?_)
    rw [profile,add_sub_cancel_left]
    exact average_along d (.inr rfl) q
  have y : m * min 1 x₂ ≤ ‖P (profile d.profile.data x₁ x₂)‖ := by
    refine (j 2 (.inr rfl) x₂ q).trans (h.norm_le (average_along d (.inr rfl) q) ?_)
    rw [profile,add_sub_cancel_right]
    exact average_along d (.inl rfl) p
  linarith only [w,y,mul_le_mul_of_nonneg_left (min_add p q) a.le]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
