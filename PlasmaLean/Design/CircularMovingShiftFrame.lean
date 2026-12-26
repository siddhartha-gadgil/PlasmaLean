/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShiftWork
public import PlasmaLean.Design.CircularMovingWeakCrossUniform

/-! # Regular translated frames and bounds for their time derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
open Filter Topology


open Set Fields Real CoilControl CoilControl.SmoothBoundary
open scoped ContDiff RealInnerProductSpace


variable {P : AmbientShift} {i : CurvedFace} {e : Plane} {B : Space → Space}

/-- The ambient inverse derivative pulls a tangential field back to its original
chart, leaving only the translated angular coefficients and the area ratio. -/
theorem Translates.shiftField_frame (shift : P.Translates i e)
    {A : Plane → Plane} (frame : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q))
    (t : ℝ) (q : Plane) :
    P.shiftField i e B t q = (i.area (q+t • e) / i.area q) •
      fderiv ℝ i.toTestFace.map q (A (q+t • e)) := by
  let K := i.toTestFace.map
  have eq : P.move (-t) ∘ K = fun p => K (p + (-t) • e) := funext (shift (-t))
  have d := fderiv_comp (q+t • e) ((P.regular (-t)).differentiable (by simp) _)
    (show DifferentiableAt ℝ K (q+t • e) from (i.ak _ trivial).differentiableAt)
  rw [eq,fderiv_comp_add_right,neg_smul,add_neg_cancel_right] at d
  rw [shiftField,← frame]
  exact congrArg (fun f : Plane →L[ℝ] Space =>
    (i.area (q+t • e) / i.area q) • f (A (q+t • e))) d.symm

/-- Trace regularity and pointwise tangency, with no ambient regularity assumption. -/
structure RegularTangent (i : CurvedFace) (F : ℝ → Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ (fun p : ℝ × Plane => F p.1 (i.toTestFace.map p.2))
  tangent : ∀ t q, ⟪F t (i.toTestFace.map q),i.N q⟫ = 0

theorem Translates.regular (shift : P.Translates i e)
    {A : Plane → Plane} (ca : ContDiff ℝ ∞ A)
    (frame : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q)) :
    RegularTangent i (P.transported i B) := by
  constructor
  · simp_rw [shift.transported_eq,shift.shiftField_frame frame]
    have c : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2 + p.1 • e) :=
      contDiff_snd.add (contDiff_fst.smul contDiff_const)
    exact ((i.area_smooth.comp c).div (i.area_smooth.comp contDiff_snd)
      (fun p => (jac_positive i.toClockFace p.2).ne')).smul
      ((i.ak.fderiv.contDiff.comp contDiff_snd).clm_apply (ca.comp c))
  · intro t q
    rw [shift.transported_eq,shift.shiftField_frame frame,real_inner_smul_left,i.normal,mul_zero]

theorem Translates.regular_X (shift : P.Translates i e) :
    RegularTangent i (P.transported i i.X) :=
  shift.regular i.frame.choose_spec.choose_spec.1.contDiff i.components.1

theorem Translates.regular_Y (shift : P.Translates i e) :
    RegularTangent i (P.transported i i.Y) :=
  shift.regular i.frame.choose_spec.choose_spec.2.1.contDiff i.components.2

variable {F : ℝ → Space → Space}

/-- The time derivative at each fixed spatial point, of arbitrary order. -/
def jet (n : ℕ) (F : ℝ → Space → Space) (t : ℝ) (x : Space) :=
  iteratedDeriv n (fun v => F v x) t

theorem RegularTangent.slice (h : RegularTangent i F) (t : ℝ) :
    ContDiff ℝ 2 (F t ∘ i.toTestFace.map) :=
  (h.smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp (contDiff_const.prodMk contDiff_id)

theorem RegularTangent.time_derivative (h : RegularTangent i F) :
    RegularTangent i (fun t x => deriv (fun v => F v x) t) := by
  let G := fun p : ℝ × Plane => F p.1 (i.toTestFace.map p.2)
  have d (q : Plane) (t : ℝ) : HasDerivAt (fun v => F v (i.toTestFace.map q))
      (fderiv ℝ G (t,q) (1,0)) t := by
    have dg : Differentiable ℝ G := h.smooth.differentiable (by simp)
    have a := (dg (t,q)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))
    exact a
  constructor
  · have eq (p : ℝ × Plane) : deriv (fun v => F v (i.toTestFace.map p.2)) p.1 =
        fderiv ℝ G p (1,0) := (d _ _).deriv
    simp_rw [eq]
    exact (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  · intro t q
    rw [(d q t).deriv,real_inner_comm]
    have a := (innerSL ℝ (i.N q)).hasFDerivAt.comp_hasDerivAt t (d q t)
    have eq : (innerSL ℝ (i.N q)) ∘ (fun v => F v (i.toTestFace.map q)) = fun _ => 0 := by
      funext v
      exact (real_inner_comm _ _).trans (h.tangent v q)
    rw [eq] at a
    exact a.unique (hasDerivAt_const t 0)

theorem RegularTangent.jets (h : RegularTangent i F) (n : ℕ) : RegularTangent i (jet n F) := by
  induction n with
  | zero =>
    have eq : jet 0 F = F := by funext t x; simp [jet]
    rw [eq]
    exact h
  | succ n ih =>
    have eq : jet (n+1) F = fun t x => _root_.deriv (fun v => jet n F v x) t := by
      funext t x
      simp only [jet,iteratedDeriv_succ]
    rw [eq]
    exact ih.time_derivative

theorem Translates.jet_X (shift : P.Translates i e) (n : ℕ) :
    RegularTangent i (jet n (P.transported i i.X)) := shift.regular_X.jets n

theorem Translates.jet_Y (shift : P.Translates i e) (n : ℕ) :
    RegularTangent i (jet n (P.transported i i.Y)) := shift.regular_Y.jets n

/-- Every coordinate of the normal cross field is jointly smooth. -/
theorem RegularTangent.cross_smooth (h : RegularTangent i F) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => normalCross i (F p.1) k p.2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
    ((crossBilinear.contDiff.comp (i.normal_analytic.contDiff.comp contDiff_snd)).clm_apply h.smooth)

/-- Uniform angular first-derivative bounds on a fixed compact time interval.
Apply this to any time derivative by using `RegularTangent.jets`. -/
theorem RegularTangent.uniform (h : RegularTangent i F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k q, q ∈ angularCell →
      ‖normalCross i (F t) k q‖ ≤ M ∧ ‖fderiv ℝ (normalCross i (F t) k) q‖ ≤ M := by
  let G (k : Fin 3) := fun p : ℝ × Plane => normalCross i (F p.1) k p.2
  let K := Icc (-1:ℝ) 1 ×ˢ angularCell
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have bd (k : Fin 3) : ∃ m : ℝ, ∀ p ∈ K, ‖G k p‖ ≤ m ∧ ‖fderiv ℝ (G k) p‖ ≤ m := by
    obtain ⟨a,ha⟩ := cp.exists_bound_of_continuousOn (h.cross_smooth k).continuous.continuousOn
    obtain ⟨b,hb⟩ := cp.exists_bound_of_continuousOn
      ((h.cross_smooth k).continuous_fderiv (by simp)).continuousOn
    exact ⟨max a b,fun p hp => ⟨(ha p hp).trans (le_max_left _ _),
      (hb p hp).trans (le_max_right _ _)⟩⟩
  choose m hm using bd
  refine ⟨∑ k, |m k|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro t ht k q hq
  have b := hm k (t,q) ⟨ht,hq⟩
  have le : m k ≤ ∑ l, |m l| := (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_univ k))
  refine ⟨b.1.trans le,le_trans ?_ (b.2.trans le)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  have dg : Differentiable ℝ (G k) := (h.cross_smooth k).differentiable (by simp)
  have d := (dg (t,q)).hasFDerivAt.comp q
    ((hasFDerivAt_const (𝕜 := ℝ) t q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q))
  have e : fderiv ℝ (normalCross i (F t) k) q w = fderiv ℝ (G k) (t,q) (0,w) :=
    DFunLike.congr_fun d.fderiv w
  rw [e]
  simpa [Prod.norm_def] using (fderiv ℝ (G k) (t,q)).le_opNorm (0,w)

end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
