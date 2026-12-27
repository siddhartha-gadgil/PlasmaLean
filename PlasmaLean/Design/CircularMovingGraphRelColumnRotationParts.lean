/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageAngular
public import PlasmaLean.Design.CircularMovingGraphRelColumnDivergence

/-! # Integration by parts for conservative vector fields and diagonal rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X]
  [IsFiniteMeasureOnCompacts (volume : Measure X)]

def ZeroDiv (V : X → X) : Prop :=
  ∀ f : X → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
    (∫ x, fderiv ℝ f x (V x)) = 0

variable {F G : X → ℝ} {V : X → X}

omit [MeasureSpace X] [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)] in
theorem directional_compact (s : HasCompactSupport F) (V : X → X) :
    HasCompactSupport (fun x => fderiv ℝ F x (V x)) := by
  apply HasCompactSupport.of_support_subset_isCompact s.isCompact
  intro x hx
  by_contra h
  exact hx (by simp [fderiv_of_notMem_tsupport ℝ h])

theorem direction_integrable (c : ContDiff ℝ 1 F) (s : HasCompactSupport F)
    (h : Continuous V) : Integrable (fun x => fderiv ℝ F x (V x)) :=
  ((c.continuous_fderiv one_ne_zero).clm_apply h).integrable_of_hasCompactSupport
    (directional_compact s _)

omit [BorelSpace X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)] in
theorem ZeroDiv.parts (z : ZeroDiv V) (c : ContDiff ℝ 1 F) (d : ContDiff ℝ 1 G)
    (s : HasCompactSupport F ∨ HasCompactSupport G)
    (i : Integrable (fun x => F x * fderiv ℝ G x (V x)))
    (j : Integrable (fun x => G x * fderiv ℝ F x (V x))) :
    (∫ x, F x * fderiv ℝ G x (V x)) = -(∫ x, G x * fderiv ℝ F x (V x)) := by
  rw [← add_eq_zero_iff_eq_neg,← integral_add i j]
  have k : HasCompactSupport (F * G) := s.elim (fun a => a.mul_right) (fun a => a.mul_left)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (z _ (c.mul d) k)
  erw [fderiv_mul (c.differentiable one_ne_zero x) (d.differentiable one_ne_zero x)]
  simp

theorem ZeroDiv.smooth_parts (z : ZeroDiv V) (h : Continuous V)
    (c : ContDiff ℝ 1 F) (d : ContDiff ℝ 1 G)
    (s : HasCompactSupport F ∨ HasCompactSupport G) :
    Integrable (fun x => F x * fderiv ℝ G x (V x)) ∧
    Integrable (fun x => G x * fderiv ℝ F x (V x)) ∧
    (∫ x, F x * fderiv ℝ G x (V x)) = -(∫ x, G x * fderiv ℝ F x (V x)) := by
  have i : Integrable (fun x => F x * fderiv ℝ G x (V x)) :=
    (c.continuous.mul ((d.continuous_fderiv one_ne_zero).clm_apply h)).integrable_of_hasCompactSupport
      (s.elim (fun a => a.mul_right) (fun a => (directional_compact a V).mul_left))
  have j : Integrable (fun x => G x * fderiv ℝ F x (V x)) :=
    (d.continuous.mul ((c.continuous_fderiv one_ne_zero).clm_apply h)).integrable_of_hasCompactSupport
      (s.elim (fun a => (directional_compact a V).mul_left) (fun a => a.mul_right))
  exact ⟨i,j,z.parts c d s i j⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasureSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [IsFiniteMeasureOnCompacts (volume : Measure Z)] [SFinite (volume : Measure X)]
  [SFinite (volume : Measure Z)] {W : Z → Z}

theorem ZeroDiv.prod (v : ZeroDiv V) (w : ZeroDiv W) (cv : Continuous V) (cw : Continuous W) :
    ZeroDiv (fun x : X × Z => (V x.1,W x.2)) := by
  intro f c k
  let A := fun x : X × Z => (V x.1,(0:Z))
  let B := fun x : X × Z => ((0:X),W x.2)
  have i := direction_integrable c k (show Continuous A from
    (cv.comp continuous_fst).prodMk continuous_const)
  have j := direction_integrable c k (show Continuous B from
    continuous_const.prodMk (cw.comp continuous_snd))
  have e (x : X × Z) : (V x.1,W x.2) = A x + B x := by simp [A,B]
  simp_rw [e,map_add]
  rw [integral_add i j]
  change (∫ x, fderiv ℝ f x (A x) ∂(volume : Measure X).prod volume) +
    (∫ x, fderiv ℝ f x (B x) ∂(volume : Measure X).prod volume) = 0
  rw [integral_prod_symm _ i,integral_prod _ j]
  have l (y : Z) : (∫ x, fderiv ℝ f (x,y) (A (x,y))) = 0 := by
    have s : HasCompactSupport (fun x => f (x,y)) := by
      apply HasCompactSupport.of_support_subset_isCompact (k.isCompact.image continuous_fst)
      exact fun x a => ⟨(x,y),subset_tsupport _ a,rfl⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (v _ (c.comp (contDiff_id.prodMk contDiff_const)) s)
    erw [((c.differentiable one_ne_zero (x,y)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const y x))).fderiv]
    rfl
  have r (x : X) : (∫ y, fderiv ℝ f (x,y) (B (x,y))) = 0 := by
    have s : HasCompactSupport (fun y => f (x,y)) := by
      apply HasCompactSupport.of_support_subset_isCompact (k.isCompact.image continuous_snd)
      exact fun y a => ⟨(x,y),subset_tsupport _ a,rfl⟩
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      (w _ (c.comp (contDiff_const.prodMk contDiff_id)) s)
    erw [((c.differentiable one_ne_zero (x,y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜:=ℝ) y))).fderiv]
    rfl
  simp_rw [l,r,integral_zero,add_zero]

open Fields.QSRank Vacuum

theorem axis_conservative (i : Fin 3) : ZeroDiv (axisVelocity i) := by
  let L := crossBilinear (EuclideanSpace.single i (1:ℝ))
  have a : axisVelocity i = ⇑L := by
    funext p
    change _ = cross (EuclideanSpace.single i (1:ℝ)) p
    ext j
    fin_cases i <;> fin_cases j <;> simp [axisVelocity]
  rw [a]
  intro f c k
  have d : ContDiff ℝ 1 L := L.contDiff
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
    (integral_fieldDiv_eq_zero (c.smul d) k.smul_right)
  have z : fieldDiv L p = 0 := by
    rw [fieldDiv,L.hasFDerivAt.fderiv]
    simp [divOp,L,crossBilinear,Fin.sum_univ_three]
  erw [fieldDiv_smul (c.differentiable one_ne_zero p) (d.differentiable one_ne_zero p),
    z,mul_zero,add_zero]
  rfl

theorem tangent_conservative (i : Fin 3) : ZeroDiv (tangent i) := by
  have l : ZeroDiv (fun _ : ℝ => (0:ℝ)) := fun f _ _ => by simp
  exact l.prod (axis_conservative i) continuous_const (axisVelocity_smooth (n:=∞) i).continuous

def pairedTangent (i : Fin 3) (x : Y × Y) := (tangent i x.1,tangent i x.2)
def pairedRotation (i : Fin 3) (F : Y × Y → ℝ) (x : Y × Y) :=
  fderiv ℝ F x (pairedTangent i x)

theorem pairedTangent_smooth (i : Fin 3) : ContDiff ℝ ∞ (pairedTangent i) :=
  ((tangent_smooth i).comp contDiff_fst).prodMk ((tangent_smooth i).comp contDiff_snd)

theorem paired_conservative (i : Fin 3) : ZeroDiv (pairedTangent i) :=
  (tangent_conservative i).prod (tangent_conservative i) (tangent_smooth i).continuous
    (tangent_smooth i).continuous

theorem rotation_parts (i : Fin 3) {f g : Y → ℝ} (c : ContDiff ℝ 1 f) (d : ContDiff ℝ 1 g)
    (s : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => f x * rotation i g x) ∧
    Integrable (fun x => g x * rotation i f x) ∧
    (∫ x, f x * rotation i g x) = -(∫ x, g x * rotation i f x) :=
  (tangent_conservative i).smooth_parts (tangent_smooth i).continuous c d s

theorem paired_parts (i : Fin 3) {f g : Y × Y → ℝ} (c : ContDiff ℝ 1 f)
    (d : ContDiff ℝ 1 g) (s : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => f x * pairedRotation i g x) ∧
    Integrable (fun x => g x * pairedRotation i f x) ∧
    (∫ x, f x * pairedRotation i g x) = -(∫ x, g x * pairedRotation i f x) :=
  (paired_conservative i).smooth_parts (pairedTangent_smooth i).continuous c d s

theorem pairedRotation_smooth {f : Y × Y → ℝ} (c : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pairedRotation i f) :=
  (c.fderiv_right (by simp)).clm_apply (pairedTangent_smooth _)

theorem rotation_chain {f : Y → ℝ} {φ : ℝ → ℝ} {a : ℝ} {x : Y}
    (i : Fin 3) (c : DifferentiableAt ℝ f x) (d : HasDerivAt φ a (f x)) :
    rotation i (fun y => φ (f y)) x = a * rotation i f x := by
  unfold rotation
  erw [(d.comp_hasFDerivAt x c.hasFDerivAt).fderiv]
  simp

theorem paired_chain {f : Y × Y → ℝ} {φ : ℝ → ℝ} {a : ℝ} {x : Y × Y}
    (i : Fin 3) (c : DifferentiableAt ℝ f x) (d : HasDerivAt φ a (f x)) :
    pairedRotation i (fun y => φ (f y)) x = a * pairedRotation i f x := by
  unfold pairedRotation
  erw [(d.comp_hasFDerivAt x c.hasFDerivAt).fderiv]
  simp

theorem rotation_square (i : Fin 3) {f : Y → ℝ} (c : ContDiff ℝ 2 f)
    (s : HasCompactSupport f) :
    Integrable (fun x => rotation i f x ^ 2) ∧
    Integrable (fun x => f x * rotation i (rotation i f) x) ∧
    (∫ x, f x * rotation i (rotation i f) x) = -(∫ x, rotation i f x ^ 2) := by
  have d : ContDiff ℝ 1 (rotation i f) :=
    (c.fderiv_right (by norm_num)).clm_apply ((tangent_smooth i).of_le (by simp))
  obtain ⟨l,r,h⟩ := rotation_parts i (c.of_le (by norm_num)) d (Or.inl s)
  simp_rw [sq]
  exact ⟨r,l,h⟩

theorem paired_square (i : Fin 3) {f : Y × Y → ℝ} (c : ContDiff ℝ 2 f)
    (s : HasCompactSupport f) :
    Integrable (fun x => pairedRotation i f x ^ 2) ∧
    Integrable (fun x => f x * pairedRotation i (pairedRotation i f) x) ∧
    (∫ x, f x * pairedRotation i (pairedRotation i f) x) = -(∫ x, pairedRotation i f x ^ 2) := by
  have d : ContDiff ℝ 1 (pairedRotation i f) :=
    (c.fderiv_right (by norm_num)).clm_apply ((pairedTangent_smooth i).of_le (by simp))
  obtain ⟨l,r,h⟩ := paired_parts i (c.of_le (by norm_num)) d (Or.inl s)
  simp_rw [sq]
  exact ⟨r,l,h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
