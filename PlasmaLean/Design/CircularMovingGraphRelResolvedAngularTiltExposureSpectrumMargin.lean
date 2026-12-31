/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumRow

/-! # A pressure margin simultaneous in all instantaneous tritium kernels -/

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
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

def corrected (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (s t : ℝ) (e : Space) : Space → Space :=
  Velocity.stress (calibrated x) (J.state w Λ (S (w/Λ))) e + a.correction d₀ s t e

theorem corrected_smooth (a : Spectrum) (h : 0 ≤ s) (t : ℝ) (e : Space) :
    ContDiff ℝ 1 (a.corrected d₀ s t e) :=
  (stress_smooth d₀ e).add (a.correction_smooth d₀ h t e)

theorem correction_upper (n : ‖e‖ = 1) :
    ∃ C > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ∀ t z,
      ‖a.correction d₀ s t e z‖ ≤ C * gasFraction v w Λ z := by
  obtain ⟨C,p,k⟩ := row_data_bound d₀ n
  refine ⟨0.000024*C,by positivity,fun a s j t z => ?_⟩
  refine (a.correction_bound d₀ j t n z).trans ?_
  unfold total
  obtain ⟨i,j,_⟩ := k z
  linarith only [(abs_le.mp i).2,(abs_le.mp j).2]

theorem margin (n : ‖e‖ = 1) :
    let Y := J.state w Λ (S (w/Λ))
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ∀ t z,
      gasFraction v w Λ z ≤ δ →
      ‖pRow Y e z‖ ≤ C * gasFraction v w Λ z ∧
      ‖a.corrected d₀ s t e z‖ ≤ C * gasFraction v w Λ z ∧
      0.00025 * gasFraction v w Λ z ≤ ⟪a.corrected d₀ s t e z -
        ZB (calibrated x) (Y.scale z) • pRow Y e z,e⟫ := by
  intro Y
  obtain ⟨C,p,h⟩ := row_norm_bound d₀ n
  obtain ⟨B,q,k⟩ := correction_upper d₀ n
  obtain ⟨δ,w₀,l⟩ := ShapeBound.margins x v.sharp
  refine ⟨C+B,by positivity,δ,w₀,fun a s i t z m => ?_⟩
  obtain ⟨u,r⟩ := h z
  have y : 0 ≤ gasFraction v w Λ z :=
    (Mollifier.range d₀.width (expand Λ (outsideRegion v)) z).1
  have b := k a s i t z
  rw [corrected,Pi.add_apply,add_mul]
  refine ⟨u.trans (le_add_of_nonneg_right (mul_nonneg q.le y)),
    (norm_add_le ..).trans (add_le_add r b),?_⟩
  rcases y.eq_or_lt with y|y
  · rw [← y,mul_zero] at u r b ⊢
    rw [norm_le_zero_iff.mp u,norm_le_zero_iff.mp r,norm_le_zero_iff.mp b,smul_zero,
      add_zero,sub_self,inner_zero_left]
  rw [add_sub_right_comm,inner_add_left,response_projection _ _ n]
  have cmp := (abs_le.mp (abs_real_inner_le_norm (a.correction d₀ s t e z) e)).1
  rw [n,mul_one] at cmp
  have j := (d₀.profile.data.prepared z).physical
  have j' := (initial_scale d₀ z).1
  obtain ⟨m₁,m₂⟩ := l _ ⟨y,m⟩
  have low := launch_trace_lower d₀ z
  have p₁ := ShapeBound.margin ((by positivity : 0 ≤ 14.4 * gasFraction v w Λ z).trans low)
    (ShapeBound.lower j j' n) (ShapeBound.upper j j' n) m₁ m₂
  have c := a.correction_bound d₀ i t n z
  refine le_trans ?_ (add_le_add p₁ cmp)
  unfold total at c
  dsimp only at low c
  linarith only [low,y,c]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
