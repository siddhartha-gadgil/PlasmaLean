/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationShape

/-! # No cancellation at any finite pair of active exposures -/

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

theorem launch_visible : Visible (current₀ d) project :=
  visible_project (by rw [launch_electric]; exact current_nonzero d)

theorem average_bright (h : Visible (current₀ d) P) (r : i = 0 ∨ i = 2) (p : 0 < s) :
    Bright (current₀ d) P (average d.profile.data i s) := by
  simpa only [average_zero,sub_zero] using average_increase d h r le_rfl p

theorem average_along (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Along (current₀ d) (average d.profile.data i s) := by
  rcases p.eq_or_lt with p|p
  · rw [← p,average_zero]
    exact along_zero _
  exact (average_bright d (launch_visible d) r p).1

theorem profile_along (p : 0 ≤ s) (q : 0 ≤ t) :
    Along (current₀ d) (profile d.profile.data s t) :=
  (average_along d (.inl rfl) p).add (average_along d (.inr rfl) q)

theorem profile_gap (h : Visible (current₀ d) P) (p : 0 ≤ s) (q : 0 ≤ t) :
    Bright (current₀ d) P (current₀ d - profile d.profile.data s t) := by
  have z := (average_gap d h (.inl rfl) p).add h (average_gap d h (.inr rfl) q).1
  rw [sub_add_sub_comm,launch_current d] at z
  exact z

theorem profile_bright (h : Visible (current₀ d) P) (p : 0 ≤ s) (q : 0 ≤ t) (k : 0 < s+t) :
    Bright (current₀ d) P (profile d.profile.data s t) := by
  unfold profile
  rcases p.eq_or_lt with e|e
  · rw [add_comm]
    exact (average_bright d h (.inr rfl) (show 0 < t by linarith)).add h
      (average_along d (.inl rfl) p)
  exact (average_bright d h (.inl rfl) e).add h (average_along d (.inr rfl) q)

theorem profile_strict (h : Visible (current₀ d) P) (p : 0 ≤ s) (q : 0 ≤ t) (k : 0 < s+t) :
    ‖P (profile d.profile.data s t)‖ ∈ Ioo 0 ‖P (current₀ d)‖ :=
  ⟨norm_pos_iff.mpr (profile_bright d h p q k).nonzero,
   h.norm_lt (profile_along d p q) (profile_gap d h p q)⟩

theorem profile_increase (h : Visible (current₀ d) P) {a b : ℝ}
    (p : 0 ≤ s) (q : 0 ≤ t) (u : s ≤ a) (v : t ≤ b) (k : s+t < a+b) :
    ‖P (profile d.profile.data s t)‖ < ‖P (profile d.profile.data a b)‖ := by
  apply h.norm_lt (profile_along d p q)
  unfold profile
  rw [add_sub_add_comm]
  rcases u.eq_or_lt with rfl|u
  · rw [sub_self,zero_add]
    exact average_increase d h (.inr rfl) q (by linarith)
  apply (average_increase d h (.inl rfl) p u).add h
  rcases v.eq_or_lt with rfl|v
  · rw [sub_self]
    exact along_zero _
  exact (average_increase d h (.inr rfl) q v).1

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
