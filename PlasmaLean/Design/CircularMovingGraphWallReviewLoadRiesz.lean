/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapCombined
public import PlasmaLean.Design.CircularMovingLoadRiesz

/-! # Representing a bounded closed-test load by a volume field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank WallL2
open scoped RealInnerProductSpace ContDiff

variable {D : Set Space} {i : CurvedFace} {E : ℝ}

/-- Ambient test forms that are closed on some open neighbourhood of the
closure. The neighbourhood can depend on the test. -/
private def formsOn (D : Set Space) : Submodule ℝ (Space → Space) where
  carrier := {T | ClosedTest (closure D) T}
  zero_mem' := ⟨univ,isOpen_univ,subset_univ _,contDiffOn_const,by simp [curlOp]⟩
  add_mem' := by
    rintro T S ⟨U,o,u,c,t⟩ ⟨V,p,v,d,s⟩
    refine ⟨U ∩ V,o.inter p,subset_inter u v,
      (c.mono inter_subset_left).add (d.mono inter_subset_right),?_⟩
    intro x hx
    rw [fderiv_add ((c.contDiffAt (o.mem_nhds hx.1)).differentiableAt one_ne_zero)
      ((d.contDiffAt (p.mem_nhds hx.2)).differentiableAt one_ne_zero),
      Fields.CylAlgebra.curlOp_add,t x hx.1,s x hx.2,add_zero]
  smul_mem' := by
    rintro a T ⟨U,o,u,c,t⟩
    refine ⟨U,o,u,c.const_smul a,?_⟩
    intro x hx
    rw [fderiv_const_smul ((c.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero),
      Fields.CylAlgebra.curlOp_smul,t x hx,smul_zero]

/-- The form is represented by its restriction as an L² field.
A form may have vanishing restriction without vanishing everywhere. -/
private def restriction (cp : IsCompact (closure D)) : formsOn D →ₗ[ℝ] ShellL2 D :=
  let h := fun T : formsOn D =>
    ((show ClosedTest (closure D) T.val from T.property).mem cp).mono_measure
      (Measure.restrict_mono (subset_closure (s := D)) le_rfl)
  { toFun := fun T => (h T).toLp T.val
    map_add' := fun T S => MemLp.toLp_add (h T) (h S)
    map_smul' := fun a T => MemLp.toLp_const_smul a (h T) }

/-- Riesz representation on the range of restriction, including its
kernel. No boundary values of the resulting L² field are postulated. -/
private theorem represent (cp : IsCompact (closure D)) (pe : 0 ≤ E)
    (b : formsOn D →ₗ[ℝ] ℝ) (bd : ∀ T : formsOn D, b T ^ 2 ≤ E * bulk D T.val) :
    ∃ P : Space → Space, MemLp P 2 (volume.restrict D) ∧ bulk D P ≤ E ∧
      ∀ T : formsOn D, (∫ x in D, ⟪P x,T.val x⟫) = b T := by
  have mem (T : formsOn D) : MemLp T.val 2 (volume.restrict D) :=
    ((show ClosedTest (closure D) T.val from T.property).mem cp).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have bound (T : formsOn D) : ‖b T‖ ≤ √E * ‖restriction cp T‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt pe,
      show ‖restriction cp T‖^2 = bulk D T.val from energy_norm (mem T)]
    exact bd T
  obtain ⟨P,p,eq⟩ := test_riesz (restriction cp) b (Real.sqrt_nonneg E) bound
  refine ⟨P,Lp.memLp P,?_,fun T => (shell_inner P (mem T)).symm.trans (eq T)⟩
  rw [← energy_norm (Lp.memLp P),Lp.toLp_coeFn]
  exact (Real.le_sqrt (norm_nonneg _) pe).mp p

/-- A sheet pairing is linear on tests defined near its enclosing region. -/
private def action (inc : range (chart i) ⊆ closure D)
    {X : Space → Space} {f : Label} (cx : Continuous (X ∘ chart i)) (cf : Continuous f) :
    formsOn D →ₗ[ℝ] ℝ where
  toFun T := facePair (chart i) X f T.val
  map_add' := by
    intro S T
    have int (A : formsOn D) :
        Integrable (fun q => f q * ⟪i.area q • X (chart i q),A.val (chart i q)⟫) cellMeasure :=
      cell_integrable (cf.mul (((jac_cont i.toClockFace).smul cx).inner
        ((continuous_test (show ClosedTest (closure D) A.val from A.property)).comp_continuous
          i.ak.continuous (fun q => inc (mem_range_self q)))))
    change facePair _ _ _ (S.val + T.val) = _ + _
    simp only [facePair,Pi.add_apply,inner_add_right,mul_add]
    exact integral_add (int S) (int T)
  map_smul' := by
    intro a T
    change facePair _ _ _ (a • T.val) = a * facePair _ _ _ T.val
    simp only [facePair,Pi.smul_apply,real_inner_smul_right,mul_left_comm (f _),integral_const_mul]

variable {o : CurvedFace} {l : ℝ} {f g : Label}

/-- Taking the closure of the inner body out of the annulus has no
effect on the closed tests or on the test norm. -/
private theorem annulus (h : Nested i o) (oi : i.Outward (body i)) :
    closure (middleDomain i o) ⊆ closure (middle i o) ∧
      middleDomain i o =ᵐ[volume] middle i o := by
  have eq : closure (body i) = body i ∪ range (chart i) := i.closure_core_eq oi
  constructor
  · refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_cases b : x ∈ range (chart i)
    · exact h.near b
    exact subset_closure (show x ∈ middle i o from ⟨hx.1,fun y => hx.2 ((eq ▸ y :
      x ∈ body i ∪ range (chart i)).resolve_right b)⟩)
  have off : ∀ᵐ x ∂volume, x ∉ range (chart i) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using i.torus_null
  filter_upwards [off] with x hx
  change (x ∈ body o ∧ x ∉ body i) ↔ (x ∈ body o ∧ x ∉ closure (body i))
  rw [eq,mem_union,or_iff_left hx]

/-- Three independent applications of Riesz representation. Each field
costs at most the same test budget, so the combined cost is at most 3E.
This loss will be paid when choosing the two reference weights. -/
theorem represent_loads (h : Nested i o) (oi : i.Outward (body i))
    (cp : IsCompact (closure D)) (inc : range (chart o) ⊆ closure D)
    (u : LoadBounds i o f g l E D) :
    ∃ P Q R : Space → Space, Inside i l f P ∧ Shell i o l f g Q ∧ Outside o l D g R ∧
      magnetic i o D P Q R ≤ 3*E := by
  have first := represent h.compact u.nonneg
    (-(action (X := l • i.X) h.inside (i.ax.continuous.const_smul l) u.inner))
  have mid := represent h.middleCompact u.nonneg
    (action (X := l • i.Y) h.near (i.ay.continuous.const_smul l) u.inner -
      action (X := l • o.X) h.far (o.ax.continuous.const_smul l) u.outer)
  have last := represent cp u.nonneg
    (action (X := l • o.Y) inc (o.ay.continuous.const_smul l) u.outer)
  obtain ⟨P,p,hp,fp⟩ := first (by
    intro T
    change (-i.loadWork f (i.traceVector l i.X) T.val)^2 ≤ _
    rw [neg_sq,work_X]
    exact u.first _ T.property)
  obtain ⟨sub,ae⟩ := annulus h oi
  obtain ⟨Q,q,hq,fq⟩ := mid (by
    intro T
    change (i.loadWork f (i.traceVector l i.Y) T.val -
      o.loadWork g (o.traceVector l o.X) T.val)^2 ≤ _
    rw [work_Y,work_X,bulk,Load.energy,← setIntegral_congr_set ae]
    exact u.middle _ (restrict_test T.property sub))
  obtain ⟨R,r,hr,fr⟩ := last (by
    intro T
    change (o.loadWork g (o.traceVector l o.Y) T.val)^2 ≤ _
    rw [work_Y]
    exact u.last _ T.property)
  exact ⟨P,Q,R,⟨p,fun T t => fp ⟨T,t⟩⟩,⟨q,fun T t => fq ⟨T,t⟩⟩,
    ⟨r,fun T t => fr ⟨T,t⟩⟩,(add_le_add (add_le_add hp hq) hr).trans_eq (by ring)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap
