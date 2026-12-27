/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTaylorJac

/-! # Material energy on a straight deformation path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallPath

variable {V B : Space → Space} {D : Set Space}

@[simp] theorem pathJac_zero (V : Space → Space) (x : Space) : pathJac V 0 x = 1 := by
  simp [pathJac_eq]

theorem pathJac_rate (V : Space → Space) (x : Space) :
    deriv (fun t => pathJac V t x) 0 = fieldDiv V x := by
  simp_rw [pathJac_eq]
  have h := hasDerivAt_id' (0:ℝ)
  simpa [Pi.add_def,Pi.mul_def,Pi.pow_def] using (((h.mul_const (fieldDiv V x)).const_add 1).add
    ((h.pow 2).mul ((h.mul_const (fderiv ℝ V x).det).const_add (jacSecond V x / 2)))).deriv

theorem pathJac_pos (cv : ContDiff ℝ 2 V) (cp : IsCompact D) :
    ∃ s : ℝ, 0 < s ∧ ∀ r ∈ closedBall (0:ℝ) s, ∀ x ∈ D, 0 < pathJac V r x := by
  have op := isOpen_lt (continuous_const (y := (0:ℝ))) (pathJac_smooth cv).continuous
  have sub : ({0} : Set ℝ) ×ˢ D ⊆ {p | 0 < Function.uncurry (pathJac V) p} := by
    rintro ⟨r,x⟩ ⟨(rfl : r = 0),_⟩
    simp
  obtain ⟨U,T,o,_,u,t,inc⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  obtain ⟨s,ps,a⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (u (mem_singleton 0)))
  exact ⟨s,ps,fun r hr x hx => inc (show (r,x) ∈ U ×ˢ T from ⟨a hr,t hx⟩)⟩

def jacRest (V : Space → Space) (r : ℝ) (x : Space) :=
  jacSecond V x / 2 + r * (fderiv ℝ V x).det

/-- Exact quadratic material remainder after separating the scalar
adiabatic remainder. Continuous at zero even if the Jacobian is stationary. -/
def magRest (V B : Space → Space) (p r : ℝ) (x : Space) :=
  ‖fderiv ℝ V x (B x) - (fieldDiv V x + r * jacRest V r x) • B x‖^2 / pathJac V r x -
    2 * total B p x * jacRest V r x

theorem magRest_zero (V B : Space → Space) (p : ℝ) : magRest V B p 0 = second V B p := by
  funext x
  simp only [magRest,jacRest,zero_mul,add_zero,pathJac_zero,div_one,second,transport]
  ring

theorem rest_cont (cv : ContDiff ℝ 2 V) (cb : ContinuousOn B D) (p : ℝ)
    {S : Set ℝ} (pos : ∀ r ∈ S, ∀ x ∈ D, 0 < pathJac V r x) :
    ContinuousOn (Function.uncurry (magRest V B p)) (S ×ˢ D) := by
  have cd := cv.continuous_fderiv (by norm_num)
  have cr : Continuous (Function.uncurry (jacRest V)) :=
    (((jacSecond_cont cv).comp continuous_snd).div_const 2).add
      (continuous_fst.mul (material_det.continuous.comp (cd.comp continuous_snd)))
  have c : ContinuousOn (fun y : ℝ × Space => B y.2) (S ×ˢ D) :=
    cb.comp continuous_snd.continuousOn (fun _ h => h.2)
  have a := (cd.comp continuous_snd).continuousOn.clm_apply c
  have b := (((div_smooth cv).continuous.comp continuous_snd).add (continuous_fst.mul cr))
  have m := (a.sub (b.continuousOn.smul c)).norm.pow 2
  have w := m.div (pathJac_smooth cv).continuous.continuousOn
    (fun _ h => (pos _ h.1 _ h.2).ne')
  exact w.sub ((continuousOn_const.mul (((c.inner c).div_const 2).add
    continuousOn_const)).mul cr.continuousOn)


theorem compact_limit (cp : IsCompact (closure D)) (md : MeasurableSet D)
    {s : ℝ} (ps : 0 < s) {R : ℝ → Space → ℝ}
    (c : ContinuousOn (Function.uncurry R) (closedBall 0 s ×ˢ closure D)) :
    Tendsto (fun r => ∫ x in D, R r x) (𝓝 0) (𝓝 (∫ x in D, R 0 x)) := by
  obtain ⟨M,h⟩ := ((isCompact_closedBall _ _).prod cp).exists_bound_of_continuousOn c
  have s0 := closedBall_mem_nhds (0:ℝ) ps
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    ((continuousOn_const.integrableOn_compact cp).mono_set subset_closure) ?_
  · filter_upwards [s0] with r hr
    have g : ContinuousOn (R r) D := c.comp
      ((continuous_const (y := r)).prodMk continuous_id).continuousOn (fun _ hx => ⟨hr,subset_closure hx⟩)
    exact g.aestronglyMeasurable md
  · filter_upwards [s0] with r hr
    filter_upwards [ae_restrict_mem md] with x hx using h (r,x) ⟨hr,subset_closure hx⟩
  filter_upwards [ae_restrict_mem md] with x hx
  have g : ContinuousOn (fun r => R r x) (closedBall 0 s) :=
    c.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ hr => ⟨hr,subset_closure hx⟩)
  exact g.continuousAt s0

theorem rest_limit (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cb : ContinuousOn B (closure D)) (p : ℝ) :
    Tendsto (fun r => ∫ x in D, magRest V B p r x) (𝓝 (0:ℝ)) (𝓝 (∫ x in D, second V B p x)) := by
  obtain ⟨s,ps,pos⟩ := pathJac_pos cv cp
  have c := rest_cont cv cb p pos
  rw [← magRest_zero]
  exact compact_limit cp md ps c

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
