/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularOpposed

/-! # Strictly positive mixed coefficient and nondegenerate pure quadratic coefficients -/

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


theorem Opposed.acute (h : Opposed V A) (g : Opposed V B) (p : V ≠ 0) :
    0 < ⟪A,B⟫ := by
  let f := fun z => ⟪A z,B z⟫
  have y : ∀ᵐ z, 0 ≤ f z ∧ (f z = 0 → V z = 0) := by
    filter_upwards [h,g] with z i j
    obtain ⟨t,a,r⟩ := i
    obtain ⟨s,b,k⟩ := j
    unfold f
    rw [r,k,inner_neg_left,inner_neg_right,neg_neg,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    refine ⟨by positivity,?_⟩
    intro e
    by_contra u
    have w := norm_pos_iff.mpr u
    exact (show 0 < t * (s * ‖V z‖ ^ 2) by positivity).ne' e
  have v : 0 ≤ᵐ[volume] f := y.mono fun _ i => i.1
  rw [L2.inner_def]
  refine lt_of_le_of_ne (integral_nonneg_of_ae v) ?_
  intro e
  have z := (integral_eq_zero_iff_of_nonneg_ae v (L2.integrable_inner _ _)).mp e.symm
  apply p
  apply Lp.ext
  filter_upwards [y,z,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with a d u w
  exact (d.2 u).trans w.symm


theorem Opposed.decreases (h : Opposed V A) (p : V ≠ 0) : ⟪A,V⟫ < 0 := by
  have g : Opposed V (-V) := by
    filter_upwards [Lp.coeFn_neg V] with z e
    exact ⟨1,one_pos,by rw [e,Pi.neg_apply,one_smul]⟩
  simpa only [inner_neg_right,neg_pos] using h.acute g p

theorem coefficients_pos (d : BalancedPulse b W S w Λ L F hi rate) :
    let D := scatter d.profile.data 0
    let E := scatter d.profile.data 2
    0 < ‖D‖^2 ∧ 0 < ‖E‖^2 ∧ 0 < ⟪D,E⟫ ∧
    ⟪D,current₀ d⟫ < 0 ∧ ⟪E,current₀ d⟫ < 0 := by
  have n := current_nonzero d
  obtain ⟨a,b⟩ := opposed d
  exact ⟨(by simpa only [real_inner_self_eq_norm_sq] using a.acute a n),
    (by simpa only [real_inner_self_eq_norm_sq] using b.acute b n),a.acute b n,a.decreases n,b.decreases n⟩

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
