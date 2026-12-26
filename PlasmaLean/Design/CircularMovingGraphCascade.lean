/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeDiv

/-! # Triangular weak loads for successive translation derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


/-- An elliptic coefficient or a coefficient derivative, constant off a compact set. -/
structure MatrixData (n : ℕ) (A : ShapeCoefficient) : Prop where
  smooth : ContDiff ℝ n (⇑A)
  fixed : ∃ L : Set Space, IsCompact L ∧ ∃ B, ∀ x, x ∉ L → A x = B

/-- Loads built from compact smooth sources and matrix multiples of earlier
solutions. The recursive premise involves the same principal operator. -/
inductive Cascade (A : ShapeCoefficient) (n : ℕ) : gradientSpace U → Prop where
  | source (f : gradientSpace U) (F : Space → Space) (c : ContDiff ℝ n F)
      (k : HasCompactSupport F) (e : ∀ u : potentials,
        ⟪f,testMap U u⟫ = ∫ x in U, ⟪F x,gradient u.val x⟫) : Cascade A n f
  | add (f g : gradientSpace U) (hf : Cascade A n f) (hg : Cascade A n g) : Cascade A n (f+g)
  | sub (f g : gradientSpace U) (hf : Cascade A n f) (hg : Cascade A n g) : Cascade A n (f-g)
  | step (B : ShapeCoefficient) (w : gradientSpace U) (cb : MatrixData n B)
      (hw : Cascade A n (matrix U A w)) : Cascade A n (matrix U B w)

variable {f g : gradientSpace U} {m : ℕ}

theorem MatrixData.lower (c : MatrixData n A) (le : m ≤ n) : MatrixData m A :=
  ⟨c.smooth.of_le (by exact_mod_cast le),c.fixed⟩

theorem Cascade.lower (h : Cascade A n f) (le : m ≤ n) : Cascade A m f := by
  induction h with
  | source f F c k e => exact .source f F (c.of_le (by exact_mod_cast le)) k e
  | add f g _ _ a b => exact .add f g a b
  | sub f g _ _ a b => exact .sub f g a b
  | step B w c _ a => exact .step B w (c.lower le) a

theorem DivRep.compact_source (inc : V ⊆ U) {F : Space → Space}
    (c : ContDiff ℝ 2 F) (k : HasCompactSupport F)
    (e : ∀ u : potentials, ⟪f,testMap U u⟫ = ∫ x in U, ⟪F x,gradient u.val x⟫) :
    DivRep V 1 f := by
  have c1 : ContDiff ℝ 1 F := c.of_le (by norm_num)
  have d : ContDiff ℝ 1 (fderiv ℝ F) := c.fderiv_right (by norm_num)
  have cd : ContDiff ℝ 1 (fieldDiv F) := by unfold fieldDiv divOp; fun_prop
  refine ⟨fieldDiv F,smooth_window cd,fun u su => ?_⟩
  have h := interior_test c1 k (U := univ) (subset_univ _) u
  rw [setIntegral_univ] at h
  rw [e,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [_root_.gradient,(notMem_tsupport_iff_eventuallyEq.mp
      (show x ∉ tsupport u.val from fun h => hx (inc (su h)))).fderiv_eq,Pi.zero_def]),h,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@su x) hx)])]

theorem MatrixData.translate (c : MatrixData n A) (P : AmbientShift) :
    ∃ (M : ℝ → ShapeCoefficient) (K : Set Space), IsCompact K ∧ ContDiff ℝ n M ∧
      (∀ t x, M t x = P.shiftMatrix A t x) ∧ (∀ t x, x ∉ K → M t x = M 0 x) := by
  obtain ⟨K,ck,fk⟩ := P.compact
  obtain ⟨L,cl,B,fl⟩ := c.fixed
  have off (t : ℝ) (x : Space) (hx : x ∉ L ∪ K) : P.shiftMatrix A t x = B := by
    obtain ⟨hl,hk⟩ := not_or.mp hx
    have e : ∀ t, P.jac t x = ContinuousLinearMap.id ℝ Space := by
      intro s
      have h : P.move s =ᶠ[𝓝 x] id := by
        filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hk] with y hy
        exact fk s y hy
      rw [jac,h.fderiv_eq,fderiv_id]
    have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
    simp [shiftMatrix,piolaMatrix,backward,fk _ _ hk,e,di,fl x hl,ContinuousLinearMap.adjoint_id]
  obtain ⟨M,cM,eq⟩ := regular_family (cl.union ck) (P.shiftMatrix_regular c.smooth) off
  exact ⟨M,L ∪ K,cl.union ck,cM,eq,fun t x hx => by rw [eq,eq,off t x hx,off 0 x hx]⟩

variable (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)

include mu inv in
theorem translated_matrix {M : ℝ → ShapeCoefficient}
    (eq : ∀ t x, M t x = P.shiftMatrix A t x) :
    P.translatedOperator (matrix U A) = GraphMetric.compress U M := by
  funext s
  apply ContinuousLinearMap.ext
  intro z
  refine (testMap_dense U).induction_on (p := fun v =>
    P.translatedOperator (matrix U A) s v = GraphMetric.compress U M s v)
    z (isClosed_eq (P.translatedOperator _ _).continuous (GraphMetric.compress _ _ _).continuous) ?_
  intro u
  apply Frequency.test_ext
  intro v
  simp only [matrix,translatedOperator,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    P.pullGradient_test mu inv,compress_test,eq]
  exact P.shiftMatrix_test mu inv s A u v

include mu inv in
theorem MatrixData.operator (c : MatrixData n A) :
    ContDiff ℝ n (P.translatedOperator (matrix U A)) := by
  obtain ⟨_,_,_,sm,eq,_⟩ := c.translate P
  rw [translated_matrix mu inv eq]
  exact contDiff_const.clm_comp (((multiplier U).contDiff.comp sm).clm_comp contDiff_const)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
