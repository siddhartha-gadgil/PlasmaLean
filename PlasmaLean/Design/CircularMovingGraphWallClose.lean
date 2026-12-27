/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import PlasmaLean.Design.CircularMovingGraphWallPhysicalMinimum
public import PlasmaLean.Design.CircularMovingGraphRecoveredVacuum

/-! # Closability of the fixed-wall perturbation operator -/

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
namespace WallClose

variable {D : Set Space}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev L2box (D : Set Space) (E : Type) [NormedAddCommGroup E] :=
  Lp E 2 (volume.restrict D)

/-- Ambient representatives converging in physical L². -/
def Strong (D : Set Space) (X : ℕ → Space → E) (x : L2box D E) : Prop :=
  ∃ m : ∀ n, MemLp (X n) 2 (volume.restrict D),
    Tendsto (fun n => (m n).toLp (X n)) atTop (𝓝 x)

variable {X : ℕ → Space → E} {x : L2box D E}

theorem Strong.pair (h : Strong D X x) {A : Space → E}
    (a : MemLp A 2 (volume.restrict D)) :
    Tendsto (fun n => ∫ y in D, ⟪X n y,A y⟫) atTop (𝓝 (∫ y in D, ⟪x y,A y⟫)) := by
  obtain ⟨m,c⟩ := h
  have f : ⟪x,a.toLp A⟫ = (∫ y in D, ⟪x y,A y⟫) := by
    rw [L2.inner_def]
    exact integral_congr_ae (a.coeFn_toLp.mono fun y hy => by dsimp; rw [hy])
  rw [← f]
  apply (c.inner tendsto_const_nhds).congr'
  filter_upwards with n
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(m n).coeFn_toLp,a.coeFn_toLp] with y hy ha
  rw [hy,ha]

theorem Strong.zero_pair (h : Strong D X 0) (cp : IsCompact (closure D))
    {A : Space → E} (a : Continuous A) :
    Tendsto (fun n => ∫ y in D, ⟪X n y,A y⟫) atTop (𝓝 0) := by
  have m : MemLp A 2 (volume.restrict D) :=
    (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mpr
      (((a.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set subset_closure)
  have eq : (∫ y in D, ⟪(0 : L2box D E) y,A y⟫) = 0 := by
    rw [← integral_zero Space ℝ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero E 2 (volume.restrict D)] with y hy
    change (0 : L2box D E) y = 0 at hy
    rw [hy,inner_zero_left]
  rw [← eq]
  exact h.pair m


theorem Strong.test_zero [CompleteSpace E] (h : Strong D X x) (cp : IsCompact (closure D))
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    (test : ∀ A : Space → E, ContDiff ℝ 1 A → HasCompactSupport A → tsupport A ⊆ D →
      Tendsto (fun n => ∫ y in D, ⟪X n y,A y⟫) atTop (𝓝 0)) : x = 0 := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt cp.measure_lt_top⟩
  have it : IntegrableOn (fun y => x y) D := (Lp.memLp x).integrable (by norm_num)
  have z : ∀ᵐ y ∂volume, y ∈ interior D → x y = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (it.locallyIntegrableOn.mono_set interior_subset)
    intro φ c k s
    have sub := s.trans interior_subset
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@sub y) hy),zero_smul])]
    have g : Integrable (fun y => φ y • x y) (volume.restrict D) := by
      obtain ⟨C,b⟩ := c.continuous.bounded_above_of_compact_support k
      exact it.bdd_smul C c.continuous.aestronglyMeasurable (Eventually.of_forall b)
    apply ext_inner_left ℝ
    intro e
    rw [inner_zero_right,← integral_inner g]
    let A := fun y => φ y • e
    have ca : ContDiff ℝ 1 A := (c.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).smul contDiff_const
    have sa : tsupport A ⊆ tsupport φ := by
      apply closure_mono
      exact fun y hy no => hy (by simp [A,show φ y = 0 from no])
    have m : MemLp A 2 (volume.restrict D) :=
      (memLp_two_iff_integrable_sq_norm ca.continuous.aestronglyMeasurable).mpr
        (((ca.continuous.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set subset_closure)
    have v := tendsto_nhds_unique (h.pair m) (test A ca (k.of_isClosed_subset
      (isClosed_tsupport _) sa) (sa.trans sub))
    refine Eq.trans (integral_congr_ae ?_) v
    filter_upwards with y
    simp [A,real_inner_smul_right,real_inner_comm e]
  apply Lp.ext
  filter_upwards [ae,ae_restrict_of_ae z,Lp.coeFn_zero E 2 (volume.restrict D)] with y hy a b
  exact (a hy).trans b.symm


variable {V : ℕ → Space → Space} {B : Space → Space}
    {πd : L2box D ℝ} {Q : ShellL2 D}

private theorem div_zero {Z : Space → Space}
    (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z) (s : tsupport Z ⊆ D) :
    (∫ y in D, fieldDiv Z y) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => fieldDiv_vanish (isClosed_tsupport Z)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) y (mt (@s y) hy)),
    integral_fieldDiv_eq_zero c k]


theorem div_pair (cp : IsCompact (closure D)) {Z : Space → Space}
    (cv : ContDiff ℝ 1 Z) {φ : Space → ℝ} (c : ContDiff ℝ 1 φ) :
    (∫ y in D, fieldDiv (fun z => φ z • Z z) y) =
      (∫ y in D, ⟪Z y,gradient φ y⟫) + ∫ y in D, ⟪fieldDiv Z y,φ y⟫ := by
  have cg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  rw [← integral_add (((cv.continuous.inner cg).continuousOn.integrableOn_compact cp).mono_set
    subset_closure) ((((continuous_fieldDiv cv).inner c.continuous).continuousOn.integrableOn_compact
      cp).mono_set subset_closure)]
  apply integral_congr_ae
  filter_upwards with y
  rw [fieldDiv_smul (c.differentiable one_ne_zero _) (cv.differentiable one_ne_zero _),
    QSRank.along,real_inner_comm,inner_gradient_left,Real.inner_apply,mul_comm]

theorem div_close (cp : IsCompact (closure D)) (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    (cv : ∀ n, ContDiff ℝ 1 (V n)) (x : Strong D V 0)
    (d : Strong D (fun n => fieldDiv (V n)) πd) : πd = 0 := by
  apply d.test_zero cp ae
  intro φ c k s
  have cg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  have w := (x.zero_pair cp cg).neg
  rw [neg_zero] at w
  apply w.congr'
  filter_upwards with n
  have ss : tsupport (fun z => φ z • V n z) ⊆ tsupport φ := by
    apply closure_mono
    exact fun y hy no => hy (by simp [show φ y = 0 from no])
  have z := div_zero (D := D) (c.smul (cv n))
    (k.of_isClosed_subset (isClosed_tsupport _) ss) (ss.trans s)
  erw [div_pair cp (cv n) c] at z
  exact (neg_eq_iff_add_eq_zero.mpr z)

theorem height_test (cp : IsCompact (closure D))
    (cv : ∀ n, ContDiff ℝ 1 (V n)) (x : Strong D V 0)
    (d : Strong D (fun n => fieldDiv (V n)) 0)
    {φ : Space → ℝ} (c : ContDiff ℝ 1 φ) :
    Tendsto (fun n => ∫ y in D, fieldDiv (fun z => φ z • V n z) y) atTop (𝓝 0) := by
  have cg : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  have w := (x.zero_pair cp cg).add (d.zero_pair cp c.continuous)
  rw [add_zero] at w
  exact w.congr' (Eventually.of_forall fun n => (div_pair cp (cv n) c).symm)


private theorem curl_cont {A : Space → Space} (c : ContDiff ℝ 1 A) :
    Continuous (fieldCurl A) := by
  have d := c.continuous_fderiv one_ne_zero
  unfold fieldCurl curlOp
  fun_prop

private theorem curl_identity (cp : IsCompact (closure D)) {Z A : Space → Space}
    (cv : ContDiff ℝ 1 Z) (cb : ContDiff ℝ 1 B)
    (ca : ContDiff ℝ 1 A) (ka : HasCompactSupport A) (sa : tsupport A ⊆ D) :
    (∫ x in D, ⟪frozen Z B x,A x⟫) =
    ∫ x in D, ⟪Z x,cross (B x) (fieldCurl A x)⟫ := by
  let W := fun y => cross (Z y) (B y)
  let T := fun y => cross (W y) (A y)
  have cw : ContDiff ℝ 1 W := (crossBilinear.contDiff.comp cv).clm_apply cb
  have ct : ContDiff ℝ 1 T := (crossBilinear.contDiff.comp cw).clm_apply ca
  have s : tsupport T ⊆ tsupport A := by
    apply closure_mono
    exact fun y hy no => hy (by simp [T,show A y = 0 from no,cross,crossProduct])
  have e := div_zero ct (ka.of_isClosed_subset (isClosed_tsupport _) s) (s.trans sa)
  have d : Continuous (fun y => cross (B y) (fieldCurl A y)) :=
    (crossBilinear.continuous.comp cb.continuous).clm_apply (curl_cont ca)
  apply sub_eq_zero.mp
  rw [← integral_sub ((((curl_cont cw).inner ca.continuous).continuousOn.integrableOn_compact cp).mono_set
    subset_closure) (((cv.continuous.inner d).continuousOn.integrableOn_compact cp).mono_set subset_closure)]
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards with y
  change ⟪fieldCurl W y,A y⟫ - ⟪Z y,cross (B y) (fieldCurl A y)⟫ = fieldDiv T y
  rw [show fieldDiv T y = _ from curl_div_pair cw ca y]
  congr 1
  simp [W,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem frozen_close (cp : IsCompact (closure D)) (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    {Ω : Set Space} (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (cv : ∀ n, ContDiff ℝ 1 (V n)) (x : Strong D V 0)
    (d : Strong D (fun n => frozen (V n) B) Q) : Q = 0 := by
  obtain ⟨F,c,_,_,eq⟩ := frozen_extension cp op sub (by norm_num) cb
  apply d.test_zero cp ae
  intro A ca ka sa
  have e : Continuous (fun y => cross (F y) (fieldCurl A y)) :=
    (crossBilinear.continuous.comp c.continuous).clm_apply (curl_cont ca)
  apply (x.zero_pair cp e).congr'
  filter_upwards with n
  rw [← curl_identity cp (cv n) c ca ka sa]
  apply integral_congr_ae
  filter_upwards [ae] with y hy
  rw [eq (V n) (subset_closure (interior_subset hy))]

end WallClose
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
