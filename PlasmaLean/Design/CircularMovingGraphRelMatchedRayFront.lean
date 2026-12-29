/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayScale

/-! # The first half of the correction sees only full gas density -/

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
  {v y : Space}

theorem front_raw (a : Anchor ψ) (k : KernelBound ψ K C) (hv : ‖v‖ ≤ 1)
    {b : Space} (hb : b ∈ tsupport ψ) (hy : y ∈ K) :
    ‖tensor ψ f v b y‖ ≤ C * ‖f y‖ ∧
    ‖fderiv ℝ (fun x => tensor ψ f v x y) b‖ ≤ C * ‖f y‖ := by
  obtain ⟨p,q,_⟩ := k.bounds v hv b hb y hy
  have d := (operator_left a v y).differentiable (by simp) b
  unfold tensor
  simp_rw [← operator_apply]
  exact ⟨((operator ψ v b y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right p (norm_nonneg _)),(applied_const d _).trans
    (mul_le_mul_of_nonneg_right q (norm_nonneg _))⟩

theorem front_piece (a : Anchor ψ) (k : KernelBound ψ K C)
    (g : Along ψ θ f r M) (n : ∀ z, 0 ≤ θ z)
    (hv : ‖v‖ ≤ 1) (hy : y ∈ K) (ht : t ∈ times) (z : Space) :
    ‖piece (tensor ψ f v) z (y,t)‖ ≤ 16 * C * θ z * ‖f y‖ ∧
    ‖fderiv ℝ (fun x => piece (tensor ψ f v) x (y,t)) z‖ ≤ 16 * C * θ z * ‖f y‖ := by
  have d : DifferentiableAt ℝ (fun x => tensor ψ f v x y) (base t z y) :=
    (smooth_row a.smooth (f y) y v).differentiable (by simp) _
  obtain ⟨p,q⟩ := scaled_bounds ht d
  by_cases s : base t z y ∈ tsupport ψ ∧ y ∈ tsupport f
  · have e := g.full _ s.1 y s.2 t ht
    rw [base_eq (time_pos ht).ne'] at e
    obtain ⟨l,r⟩ := front_raw (f:=f) a k hv s.1 hy
    rw [e,mul_one,mul_assoc]
    exact ⟨p.trans (mul_le_mul_of_nonneg_left l (by norm_num)),
      q.trans (mul_le_mul_of_nonneg_left r (by norm_num))⟩
  · have e : (fun x => tensor ψ f v x y) =ᶠ[𝓝 (base t z y)] 0 := by
      by_cases m : y ∈ tsupport f
      · have b : base t z y ∈ (tsupport ψ)ᶜ := fun l => s ⟨l,m⟩
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds b] with x hx
        exact vanish_tensor _ _ _ fun e => hx e.1
      · exact Eventually.of_forall fun x => vanish_tensor _ _ _ fun e => m e.2
    obtain ⟨u,w⟩ := flat e
    have j : 0 ≤ 16*C*θ z*‖f y‖ := by have := n z; have := k.nonneg; positivity
    exact ⟨p.trans (by rw [u,norm_zero,mul_zero]; exact j),
      q.trans (by rw [w,norm_zero,mul_zero]; exact j)⟩

theorem front_average (a : Anchor ψ) (h : Load f) (c : IsCompact K)
    (k : KernelBound ψ K C) (g : Along ψ θ f r M) (n : ∀ z, 0 ≤ θ z)
    (hv : ‖v‖ ≤ 1) (z : Space) :
    ‖average K (tensor ψ f v) z‖ ≤ 16*C*θ z * ∫ y in K, ‖f y‖ ∧
    ‖fderiv ℝ (average K (tensor ψ f v)) z‖ ≤ 16*C*θ z * ∫ y in K, ‖f y‖ := by
  have d := h.tensor_local a v
  have j : IntegrableOn (fun y => 16*C*θ z*‖f y‖) K :=
    (h.integrable.norm.const_mul _).integrableOn
  rw [← integral_const_mul]
  apply average_estimate d c j j
  intro y hy
  obtain ⟨x,u⟩ := d.fibre z y
  have p : 0 ≤ 16*C*θ z*‖f y‖ := by have := n z; have := k.nonneg; positivity
  exact ⟨time_constant x p (fun _ ht => (front_piece a k g n hv hy ht z).1),
    time_constant u p (fun _ ht => (front_piece a k g n hv hy ht z).2)⟩

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
