/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayFront

/-! # The second half of the correction is controlled along each segment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ θ : Space → ℝ} {f : Space → Space} {K : Set Space} {C r M t : ℝ}
  {v b : Space}

theorem back_raw (a : Anchor ψ) (h : Load f) (s : tsupport f ⊆ K)
    (k : KernelBound ψ K C) (hv : ‖v‖ ≤ 1) (hb : b ∈ tsupport ψ) (y : Space) :
    ‖tensor ψ f v b y‖ ≤ C * ‖f y‖ ∧
    ‖fderiv ℝ (tensor ψ f v b) y‖ ≤ C * (‖fderiv ℝ f y‖ + ‖f y‖) := by
  by_cases m : y ∈ tsupport f
  · obtain ⟨p,_,q⟩ := k.bounds v hv b hb y (s m)
    have d := (operator_right a v b).differentiable (by simp) y
    have e (w : Space) : tensor ψ f v b w = operator ψ v b w (f w) := (operator_apply ..).symm
    rw [show tensor ψ f v b = fun x => operator ψ v b x (f x) from funext e,mul_add]
    exact ⟨((operator ψ v b y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right p (norm_nonneg _)),
      (applied_bound d (h.smooth.differentiable (by simp) y)).trans
        (add_le_add (mul_le_mul_of_nonneg_right p (norm_nonneg _))
          (mul_le_mul_of_nonneg_right q (norm_nonneg _)))⟩
  · have g : tensor ψ f v b =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds m] with x hx
      exact vanish_tensor _ _ _ (fun a => hx a.2)
    obtain ⟨p,q⟩ := flat g
    rw [p,q,norm_zero,norm_zero]
    have := k.nonneg
    exact ⟨by positivity,by positivity⟩

theorem back_piece (a : Anchor ψ) (h : Load f) (s : tsupport f ⊆ K)
    (k : KernelBound ψ K C) (hv : ‖v‖ ≤ 1) (hb : b ∈ tsupport ψ)
    (ht : t ∈ times) (z : Space) :
    ‖piece (Function.swap (tensor ψ f v)) z (b,t)‖ ≤ 16 * C * ‖f (base t z b)‖ ∧
    ‖fderiv ℝ (fun x => piece (Function.swap (tensor ψ f v)) x (b,t)) z‖ ≤
      16 * C * (‖fderiv ℝ f (base t z b)‖ + ‖f (base t z b)‖) := by
  have d : DifferentiableAt ℝ (tensor ψ f v b) (base t z b) :=
    (h.tensor_local a v).flip.initial b _
  obtain ⟨p,q⟩ := scaled_bounds ht d
  obtain ⟨l,u⟩ := back_raw a h s k hv hb (base t z b)
  rw [mul_assoc,mul_assoc]
  exact ⟨p.trans (mul_le_mul_of_nonneg_left l (by norm_num)),
    q.trans (mul_le_mul_of_nonneg_left u (by norm_num))⟩

theorem base_continuous (z b : Space) : ContinuousOn (fun t => base t z b) times := by
  unfold base
  exact (continuousOn_id.inv₀ (fun _ h => (time_pos h).ne')).smul
    (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).smul continuousOn_const))

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
