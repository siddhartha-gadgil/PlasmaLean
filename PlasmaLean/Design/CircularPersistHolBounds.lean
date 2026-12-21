/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHolCurve

/-! # Uniform complex strip about a lifted analytic curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

open Metric

theorem hol_bounds {X : ℂ → Angles} (ax : ∀ t : ℝ, AnalyticAt ℂ X t)
    (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) {D : ℝ} (pd : 0 < D) :
    ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ z : ℂ, |z.im| < d →
      AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ M ∧ dist (X z) (X z.re) < D := by
  let F := fun (t d M : ℝ) => ∀ z ∈ closedBall (t:ℂ) d,
    DifferentiableAt ℂ X z ∧ ‖deriv X z‖ ≤ M ∧ dist (X z) (X z.re) < D
  have pp (d M : ℝ) : Function.Periodic (fun t => F t d M) (2*π) := by
    have shift (z : ℂ) :
        (DifferentiableAt ℂ X (z+2*π) ∧ ‖deriv X (z+2*π)‖ ≤ M ∧
          dist (X (z+2*π)) (X (z+2*π).re) < D) ↔
        (DifferentiableAt ℂ X z ∧ ‖deriv X z‖ ≤ M ∧ dist (X z) (X z.re) < D) := by
      have der : deriv X (z+2*π) = deriv X z := by
        rw [deriv,deriv,← fderiv_comp_add_right,funext per,fderiv_add_const]
      have di : DifferentiableAt ℂ X (z+2*π) ↔ DifferentiableAt ℂ X z := by
        rw [← differentiableAt_comp_add_right,funext per,differentiableAt_add_const_iff]
      rw [di,der,per,show ((z+2*π).re : ℂ) = (z.re : ℂ)+2*π by simp,per,dist_add_right]
    intro t
    apply propext
    constructor
    · intro h z hz
      exact (shift z).mp (h _ (by simpa [mem_closedBall] using hz))
    · intro h z hz
      have mem : z-2*π ∈ closedBall (t:ℂ) d := by
        rw [mem_closedBall,← dist_add_right _ _ (2*(π:ℂ)),sub_add_cancel]
        simpa [mem_closedBall] using hz
      simpa only [sub_add_cancel] using (shift _).mpr (h _ mem)
  have mono (t d M d' M' : ℝ) (h : F t d M) (_ : 0 < d') (hd : d' ≤ d) (hm : M ≤ M') :
      F t d' M' := by
    intro z hz
    obtain ⟨a,b,c⟩ := h _ (closedBall_subset_closedBall hd hz)
    exact ⟨a,b.trans hm,c⟩
  have loc (t : ℝ) : ∃ d M, 0 < d ∧ ∀ᶠ u in 𝓝 t, F u d M := by
    have cx := (ax t).continuousAt
    have cr : ContinuousAt (fun z : ℂ => X z.re) t :=
      cx.comp (f := fun z : ℂ => (z.re : ℂ)) (by fun_prop)
    have h : ∀ᶠ z in 𝓝 (t:ℂ), DifferentiableAt ℂ X z ∧ ‖deriv X z‖ ≤ ‖deriv X t‖+1 ∧
        dist (X z) (X z.re) < D := by
      filter_upwards [(ax t).eventually_analyticAt,
        (ax t).deriv.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)),
        (cx.dist cr).eventually (gt_mem_nhds (by simpa using pd))] with z a b c
      exact ⟨a.differentiableAt,b.le,c⟩
    obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp h
    refine ⟨r/2,‖deriv X t‖+1,half_pos pr,?_⟩
    filter_upwards [closedBall_mem_nhds t (half_pos pr)] with u hu
    intro z hz
    apply sub
    have e : dist (u:ℂ) (t:ℂ) ≤ r/2 := by
      rw [Complex.isometry_ofReal.dist_eq]
      exact mem_closedBall.mp hu
    exact (dist_triangle z (u:ℂ) (t:ℂ)).trans ((add_le_add (mem_closedBall.mp hz) e).trans
      (by rw [add_halves]))
  obtain ⟨d,M,pd',bd⟩ := RotationSeries.periodic_bound F pp mono loc
  have go (z : ℂ) (hz : |z.im| < d) := bd z.re z (by
    rw [mem_closedBall,Complex.dist_of_re_eq (by simp)]
    simpa [Real.dist_eq] using hz.le)
  have diff : DifferentiableOn ℂ X {z : ℂ | |z.im| < d} :=
    fun z hz => (go z hz).1.differentiableWithinAt
  refine ⟨d,max M 1,pd',lt_max_of_lt_right one_pos,?_⟩
  intro z hz
  exact ⟨diff.analyticAt ((isOpen_lt (Complex.continuous_im.abs) continuous_const).mem_nhds hz),
    (go z hz).2.1.trans (le_max_left _ _),(go z hz).2.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist
