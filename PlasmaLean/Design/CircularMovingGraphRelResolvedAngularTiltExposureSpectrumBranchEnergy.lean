/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumBranch

/-! # Exact scalar images of the limiting velocity set -/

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


theorem branch_along {i : Fin 6} (r : i = 0 ∨ i = 2) (x : A ∈ branch d₀ i) :
    Along (current₀ d₀) A ∧ Along (current₀ d₀) (Relaxation.share d₀.profile.data i - A) := by
  rcases x with h|⟨t,y,rfl⟩
  · rw [h,sub_self]
    exact ⟨((launch_visible d₀).bright (share_forward d₀ r)).1,along_zero _⟩
  exact ⟨average_along d₀ r y,(average_gap d₀ (launch_visible d₀) r y).1⟩

theorem limit_order (x : A ∈ limitSet d₀) :
    Along (current₀ d₀) A ∧ Along (current₀ d₀) (current₀ d₀ - A) ∧
    ∃ i : Fin 6, (i = 0 ∨ i = 2) ∧ Along (current₀ d₀) (A - Relaxation.share d₀.profile.data i) := by
  rcases x with ⟨V,y,rfl⟩|⟨V,y,rfl⟩
  · obtain ⟨n,k⟩ := branch_along (.inl rfl) y
    have z := ((launch_visible d₀).bright (share_forward d₀ (.inr rfl))).1
    refine ⟨n.add z,?_,2,.inr rfl,by rwa [add_sub_cancel_right]⟩
    simpa only [← Relaxation.launch_current d₀,add_sub_add_right_eq_sub] using k
  obtain ⟨n,k⟩ := branch_along (.inr rfl) y
  have z := ((launch_visible d₀).bright (share_forward d₀ (.inl rfl))).1
  refine ⟨z.add n,?_,0,.inl rfl,by rwa [add_sub_cancel_left]⟩
  simpa only [← Relaxation.launch_current d₀,add_sub_add_left_eq_sub] using k

theorem limit_bound (x : A ∈ limitSet d₀) : ‖A‖ ≤ ‖current₀ d₀‖ :=
  (identity_visible d₀).norm_le (limit_order x).1 (limit_order x).2.1

def level (P : MaxwellGroup.State →L[ℝ] H) (A : MaxwellGroup.State) := energyRate ‖P A‖

theorem limit_image (h : Visible (current₀ d₀) P) :
    level P '' limitSet d₀ = Icc (critical d₀ P) (level P (current₀ d₀)) := by
  apply Subset.antisymm
  · rintro _ ⟨A,x,rfl⟩
    obtain ⟨n,k,i,r,u⟩ := limit_order x
    have y : critical d₀ P ≤ plateau d₀ P i := by
      rcases r with rfl|rfl
      · exact min_le_left ..
      exact min_le_right ..
    have o := h.norm_le (h.bright (share_forward d₀ r)).1 u
    exact ⟨y.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) o 2) unit_pos.le),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le n k) 2) unit_pos.le⟩
  obtain ⟨i,r,k⟩ := weaker d₀ P
  have u : Continuous (level P) := continuous_const.mul (P.continuous.norm.pow 2)
  rw [← k]
  exact (limit_connected d₀).intermediate_value (share_mem d₀ r)
    (current_mem d₀) u.continuousOn

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
