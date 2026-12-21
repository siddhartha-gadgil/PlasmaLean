/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPathPressure

/-! # Recognizing differentiability by limiting differentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}

theorem Reachable.upper (r : Reachable F q P) (h : SecondBound F D R)
    (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F) (pe : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), F (q+v)-F q-P v ≤ ε*‖v‖ := by
  obtain ⟨G,d,e,b⟩ := r.support h pd pr lf
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp d).bound pe] with v hv
  simp only [Real.norm_eq_abs,abs_le,neg_apply] at hv
  linarith [b (q+v),hv.1]

private theorem unique_near (lf : LipschitzWith L F)
    (uniq : ∀ J, Reachable F q J → J = P) (pe : 0 < ε) :
    ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ F x → ‖fderiv ℝ F x-P‖ < ε := by
  by_contra n
  obtain ⟨x,tx,hx⟩ := exists_seq_forall_of_frequently (show ∃ᶠ x in 𝓝 q,
    ¬ (DifferentiableAt ℝ F x → ‖fderiv ℝ F x-P‖ < ε) from by simpa only [Filter.Frequently,not_not] using n)
  push Not at hx
  have bd (n : ℕ) : fderiv ℝ F (x n) ∈ Metric.closedBall 0 (L:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_fderiv_le_of_lipschitz ℝ lf
  obtain ⟨J,_,φ,mono,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  have e := uniq J ⟨x ∘ φ,fun n => (hx _).1,tx.comp mono.tendsto_atTop,lim⟩
  have l : ε ≤ ‖J-P‖ := ge_of_tendsto (lim.sub_const P).norm
    (Eventually.of_forall fun n => (hx (φ n)).2)
  rw [e,sub_self,norm_zero] at l
  exact pe.not_ge l

theorem Reachable.differentiable_of_unique (r : Reachable F q P) (h : SecondBound F D R)
    (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F)
    (uniq : ∀ J, Reachable F q J → J = P) : HasFDerivAt F P q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε pe
  obtain ⟨δ,pδ,u⟩ := h.uniform_upper pd pr (half_pos pe)
  obtain ⟨a,pa,near⟩ := Metric.mem_nhds_iff.mp (unique_near lf uniq (half_pos pe))
  have dense : Dense {x | DifferentiableAt ℝ F x} :=
    Measure.dense_of_ae (μ := (volume.prod volume : Measure (ℝ × ℝ))) lf.ae_differentiableAt
  filter_upwards [r.upper h pd pr lf pe,Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min pδ pa)]
    with v up hv
  simp only [Real.norm_eq_abs,abs_le]
  refine ⟨?_,up⟩
  obtain ⟨x,dx,tx⟩ := mem_closure_iff_seq_limit.mp (dense (q+v))
  have nv : dist (q+v) q < min δ a := by simpa [Metric.mem_ball] using hv
  have b : F q-F (q+v)-P (q-(q+v)) ≤ ε*‖q-(q+v)‖ := by
    apply le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.sub ((lf.continuous.tendsto _).comp tx)).sub
        ((P.continuous.tendsto _).comp (tx.const_sub q))) ((tx.const_sub q).norm.const_mul ε)
    filter_upwards [tx.eventually (Metric.isOpen_ball.mem_nhds nv)] with n hn
    have l : ‖q-x n‖ < min δ a := by rw [← dist_eq_norm,dist_comm]; exact hn
    have j := u (x n) (dx n) (q-x n) (lt_min_iff.mp l).1.le
    rw [add_sub_cancel] at j
    have e : ‖fderiv ℝ F (x n)-P‖ < ε/2 :=
      near (Metric.mem_ball.mpr (by rw [dist_comm,dist_eq_norm]; exact (lt_min_iff.mp l).2)) (dx n)
    have k := ((fderiv ℝ F (x n)-P).le_opNorm (q-x n)).trans
      (mul_le_mul_of_nonneg_right e.le (norm_nonneg _))
    rw [sub_apply,Real.norm_eq_abs,abs_le] at k
    change F q-F (x n)-P (q-x n) ≤ ε*‖q-x n‖
    linarith [k.2]
  rw [show q-(q+v) = -v by abel,map_neg,norm_neg] at b
  linarith

end PlasmaLean.Circular.Construction.Flow
