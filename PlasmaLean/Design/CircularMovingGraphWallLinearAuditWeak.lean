/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTraction

/-! # Distributional plasma operators as closed relations -/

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

variable {D Ω : Set Space} {Z B : Space → Space} {Y : Type} [TopologicalSpace Y]
  {X Q : Y → ShellL2 D} {d : Y → L2box D ℝ}

def WeakDiv (D : Set Space) (X : ShellL2 D) (d : L2box D ℝ) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ interior D → green D X d φ = 0

def WeakFrozen (D : Set Space) (B : Space → Space) (X Q : ShellL2 D) : Prop :=
  ∀ A : Space → Space, ContDiff ℝ 1 A → tsupport A ⊆ interior D →
    (∫ y in D, ⟪Q y,A y⟫) = ∫ y in D, ⟪X y,cross (B y) (fieldCurl A y)⟫

private theorem compact_div {Z : Space → Space} (c : ContDiff ℝ 1 Z)
    (cp : IsCompact (closure D)) (s : tsupport Z ⊆ D) :
    (∫ y in D, fieldDiv Z y) = 0 := by
  have k : HasCompactSupport Z := cp.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => fieldDiv_vanish (isClosed_tsupport Z)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) y (mt (@s y) hy)),
    integral_fieldDiv_eq_zero c k]

theorem div_smooth (cp : IsCompact (closure D)) (c : ContDiff ℝ 1 Z) :
    WeakDiv D ((mem cp c.continuous).toLp Z)
      ((mem cp (continuous_fieldDiv c)).toLp (fieldDiv Z)) := by
  intro φ h s
  rw [green_smooth cp c h]
  exact compact_div (h.smul c) cp ((tsupport_smul_subset_left φ Z).trans (s.trans interior_subset))

theorem div_closed (cp : IsCompact (closure D)) (a : Continuous X) (b : Continuous d) :
    IsClosed {y | WeakDiv D (X y) (d y)} := by
  simp only [WeakDiv,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_eq (continuous_green cp c a b) continuous_const

theorem curl_cont {A : Space → Space} (c : ContDiff ℝ 1 A) :
    Continuous (fieldCurl A) := by
  have d := c.continuous_fderiv one_ne_zero
  unfold fieldCurl curlOp
  fun_prop

theorem field_test (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    {A : Space → Space} (c : ContDiff ℝ 1 A) :
    MemLp (fun y => cross (B y) (fieldCurl A y)) 2 (volume.restrict D) := by
  obtain ⟨F,h,_,e,_⟩ := frozen_extension cp op sub (by norm_num) cb
  have t : Continuous (fun y => cross (F y) (fieldCurl A y)) :=
    (crossBilinear.continuous.comp h.continuous).clm_apply (curl_cont c)
  apply (mem cp t).ae_eq
  filter_upwards [ae_restrict_mem md] with y hy
  rw [e (subset_closure hy)]

theorem frozen_closed (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (a : Continuous X) (b : Continuous Q) :
    IsClosed {y | WeakFrozen D B (X y) (Q y)} := by
  simp only [WeakFrozen,ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun c => isClosed_iInter fun _ => ?_
  simp only [tested (mem cp c.continuous),tested (field_test cp md op sub cb c)]
  exact isClosed_eq (b.inner continuous_const) (a.inner continuous_const)

theorem curl_pair (cp : IsCompact (closure D)) (cz : ContDiff ℝ 1 Z) (cb : ContDiff ℝ 1 B)
    {A : Space → Space} (c : ContDiff ℝ 1 A) (s : tsupport A ⊆ D) :
    (∫ x in D, ⟪frozen Z B x,A x⟫) =
      ∫ x in D, ⟪Z x,cross (B x) (fieldCurl A x)⟫ := by
  let W := fun y => cross (Z y) (B y)
  let T := fun y => cross (W y) (A y)
  have cw : ContDiff ℝ 1 W := (crossBilinear.contDiff.comp cz).clm_apply cb
  have ct : ContDiff ℝ 1 T := (crossBilinear.contDiff.comp cw).clm_apply c
  have t : tsupport T ⊆ tsupport A := by
    apply closure_mono
    exact fun y hy no => hy (by simp [T,show A y = 0 from no,cross,crossProduct])
  have d : Continuous (fun y => cross (B y) (fieldCurl A y)) :=
    (crossBilinear.continuous.comp cb.continuous).clm_apply (curl_cont c)
  apply sub_eq_zero.mp
  rw [← integral_sub ((((curl_cont cw).inner c.continuous).continuousOn.integrableOn_compact cp).mono_set
    subset_closure) (((cz.continuous.inner d).continuousOn.integrableOn_compact cp).mono_set subset_closure)]
  refine Eq.trans (integral_congr_ae ?_) (compact_div ct cp (t.trans s))
  filter_upwards with y
  change ⟪fieldCurl W y,A y⟫ - ⟪Z y,cross (B y) (fieldCurl A y)⟫ = fieldDiv T y
  rw [show fieldDiv T y = _ from curl_div_pair cw c y]
  congr 1
  simp [W,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem frozen_smooth (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (op : IsOpen Ω) (sub : closure D ⊆ Ω) (cb : ContDiffOn ℝ 1 B Ω)
    (cz : ContDiff ℝ 1 Z) :
    WeakFrozen D B ((mem cp cz.continuous).toLp Z)
      ((frozen_local_mem cp op sub cz cb).toLp (frozen Z B)) := by
  intro A c s
  obtain ⟨F,h,_,e,t⟩ := frozen_extension cp op sub (by norm_num) cb
  refine Eq.trans (integral_congr_ae ?_) ((curl_pair cp cz h c (s.trans interior_subset)).trans
    (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem md,(frozen_local_mem cp op sub cz cb).coeFn_toLp] with y hy m
    rw [m,t Z (subset_closure hy)]
  filter_upwards [ae_restrict_mem md,(mem cp cz.continuous).coeFn_toLp] with y hy m
  rw [m,e (subset_closure hy)]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
