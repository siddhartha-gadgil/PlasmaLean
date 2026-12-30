/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditBudget

/-! # Interchanging a smoothed test and a smoothed displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}
variable {A : Space → Space}

def probe (V : Space → Space) (t : ℝ) (X : ShellL2 D) (A : Space → Space)
    (x y : Space) := ⟪A x,mask V t x y • X y⟫

theorem probe_int (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) (c : Continuous A) :
    Integrable (Function.uncurry (probe V t X A))
      ((volume.restrict D).prod (volume.restrict D)) := by
  obtain ⟨L,q,h⟩ := estimate
  have m : Continuous (Function.uncurry (mask V t)) :=
    (smooth_kernel t).continuous.comp
      (continuous_fst.sub ((smooth_point r t).continuous.comp continuous_snd))
  have i : Integrable (fun x => ‖A x‖) (volume.restrict D) :=
    ((c.norm.continuousOn.integrableOn_compact cp).mono_set subset_closure)
  apply ((i.mul_prod (local_int cp X).norm).const_mul (scale t * L)).mono'
    ((c.comp continuous_fst).aestronglyMeasurable.inner
      (m.aestronglyMeasurable.smul (Lp.memLp X).aestronglyMeasurable.comp_snd))
  filter_upwards with z
  change ‖⟪A z.1,mask V t z.1 z.2 • X z.2⟫‖ ≤ _
  apply (norm_inner_le_norm _ _).trans
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h t p _).1
    (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

theorem swap (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) (c : Continuous A) :
    (∫ x in D, ⟪motion V t X x,A x⟫) =
      ∫ y in D, ∫ x in D, probe V t X A x y := by
  rw [← integral_integral_swap (probe_int cp r p X c)]
  apply integral_congr_ae
  filter_upwards with x
  exact (real_inner_comm _ _).trans
    (integral_inner (scale_int (mem cp (smooth_mask r t x).continuous) X) (A x)).symm

theorem column_total (p : 0 < t) (h : Centered D V t) (hy : y ∈ D) :
    (∫ x in D, mask V t x y) = 1 := by
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) (total p (point V t y))
  intro x hx
  have a : t < ‖x-point V t y‖ := lt_of_not_ge fun no => hx
    (interior_subset (h y (subset_closure hy) (mem_closedBall_iff_norm.mpr no)))
  exact (far p a).eq_of_nhds

theorem test_lip (cp : IsCompact (closure D)) (c : ContDiff ℝ 1 A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ D, ∀ y ∈ D, ‖A x - A y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨F,r,k,e⟩ := cut_regular cp isOpen_univ (subset_univ _) (by norm_num) c.contDiffOn
  obtain ⟨L,b⟩ := (r.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (k.fderiv ℝ)
  refine ⟨L,(norm_nonneg _).trans (b 0),?_⟩
  intro x hx y hy
  rw [← (e x (subset_closure hx)).eq_of_nhds,← (e y (subset_closure hy)).eq_of_nhds]
  exact (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => r.differentiable one_ne_zero z) (fun z _ => b z) (mem_univ _) (mem_univ _)

theorem column_test (cp : IsCompact (closure D)) (c : Continuous A) (X : ShellL2 D)
    (p : 0 < t) (h : Centered D V t) (hy : y ∈ D) :
    (∫ x in D, probe V t X A x y) - ⟪X y,A y⟫ =
      ∫ x in D, mask V t x y * ⟪A x-A y,X y⟫ := by
  have m : Continuous (fun x => mask V t x y) :=
    (smooth_kernel t).continuous.comp (continuous_id.sub continuous_const)
  have i : Integrable (fun x => probe V t X A x y) (volume.restrict D) :=
    ((c.inner (m.smul continuous_const)).continuousOn.integrableOn_compact cp).mono_set
      subset_closure
  have j : Integrable (fun x => mask V t x y * ⟪X y,A y⟫) (volume.restrict D) :=
    ((m.mul continuous_const).continuousOn.integrableOn_compact cp).mono_set subset_closure
  have l := integral_sub i j
  rw [integral_mul_const,column_total p h hy,one_mul] at l
  rw [← l]
  apply integral_congr_ae
  filter_upwards with x
  rw [probe,real_inner_smul_right,real_inner_comm (A y) (X y),inner_sub_left,mul_sub]

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
