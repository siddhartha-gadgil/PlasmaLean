/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedLawActual
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Frozen-field cancellation on paired momentum fibers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

private def embedAt (z : ℝ) (y : Space × Y) : Y × Y := ((z,y.1),y.2)

theorem frozen_zero (i : Fin 3) (F : ℝ → Y × Y → ℝ)
    (c : ∀ z, ContDiff ℝ 1 (F z)) (k : ∀ z, HasCompactSupport (F z))
    (a : Integrable (fun x => pairedRotation i (F x.1.1) x)) :
    (∫ x, pairedRotation i (F x.1.1) x) = 0 := by
  let g := fun x : Y × Y => pairedRotation i (F x.1.1) x
  let h := fun x : ℝ × Space × Y => g (embedAt x.1 x.2)
  have p := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure Space)
    (volume : Measure Y)
  have j := p.symm MeasurableEquiv.prodAssoc
  have ih : Integrable h ((volume : Measure ℝ).prod volume) :=
    j.integrable_comp_of_integrable a
  change (∫ x, g x) = 0
  have e : (∫ x, h x ∂(volume : Measure ℝ).prod volume) = ∫ x, g x :=
    j.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding g
  rw [← e,integral_prod _ ih]
  have u (z : ℝ) : (∫ y, h (z,y)) = 0 := by
    have ce : ContDiff ℝ 1 (embedAt z) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have sk : HasCompactSupport (F z ∘ embedAt z) := by
      apply HasCompactSupport.of_support_subset_isCompact
        ((k z).isCompact.image (show Continuous (fun x : Y × Y => (x.1.2,x.2)) by fun_prop))
      exact fun y hy => ⟨embedAt z y,subset_tsupport _ hy,rfl⟩
    have s := (axis_conservative i).prod (tangent_conservative i)
      (axisVelocity_smooth (n:=∞) i).continuous (tangent_smooth i).continuous
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      (s _ ((c z).comp ce) sk)
    erw [(((c z).differentiable one_ne_zero (embedAt z y)).hasFDerivAt.comp y
      (((hasFDerivAt_const z y).prodMk (hasFDerivAt_fst ..)).prodMk (hasFDerivAt_snd ..))).fderiv]
    rfl
  simp_rw [u,integral_zero]

private def coord (v : Space) (x : Y × Y) := Harmonic.linear v x.1.2

private theorem coord_smooth (v : Space) : ContDiff ℝ ∞ (coord v) :=
  (Harmonic.linear_smooth v).comp (contDiff_snd.comp contDiff_fst)

private theorem coord_rot (i : Fin 3) (v : Space) (x : Y × Y) :
    pairedRotation i (coord v) x = ⟪axisVelocity i x.1.2,v⟫ := by
  have c : ContDiff ℝ ∞ (fun y : Y => Harmonic.linear v y.2) :=
    (Harmonic.linear_smooth v).comp contDiff_snd
  unfold coord
  rw [paired_fst i (c.differentiable (by simp)),rotation_eq c]
  exact Harmonic.linear_rot _ _ _

private theorem coord_twice (i : Fin 3) (v : Space) (x : Y × Y) :
    pairedRotation i (pairedRotation i (coord v)) x =
      ⟪axisVelocity i (axisVelocity i x.1.2),v⟫ := by
  rw [funext (coord_rot i v)]
  let A := crossBilinear (EuclideanSpace.single i (1:ℝ))
  have e : axisVelocity i = ⇑A := by
    funext p
    change _ = cross (EuclideanSpace.single i (1:ℝ)) p
    ext j
    fin_cases i <;> fin_cases j <;> simp [axisVelocity]
  let L := (innerSL ℝ v).comp (A.comp ((ContinuousLinearMap.snd ℝ ℝ Space).comp
    (ContinuousLinearMap.fst ℝ Y Y)))
  simp_rw [real_inner_comm v _,e]
  change fderiv ℝ L x (pairedTangent i x) = _
  rw [L.hasFDerivAt.fderiv]
  unfold pairedTangent tangent
  rw [e]
  rfl

private theorem coord_sum (v : Space) (x : Y × Y) :
    (∑ i, pairedRotation i (pairedRotation i (coord v)) x) = -2 * ⟪x.1.2,v⟫ := by
  simp_rw [coord_twice]
  simp [Fin.sum_univ_three,axisVelocity,PiLp.inner_apply]
  ring

variable {B : ℝ} {E : ℝ → Space} {F : Y × Y → ℝ}

private theorem linear_int (c : Continuous F) (s : HasCompactSupport F)
    (e : Measurable E) (b : ∀ z, ‖E z‖ ≤ B) {g : Space → Space} (h : Continuous g) :
    Integrable (fun x => F x * ⟪g x.1.2,E x.1.1⟫) := by
  have l : Integrable (fun x : Y × Y => ‖F x‖ * (‖g x.1.2‖ * B)) :=
    (c.norm.mul (((h.comp (continuous_snd.comp continuous_fst)).norm).mul continuous_const)
      ).integrable_of_hasCompactSupport s.norm.mul_right
  refine l.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs (⟪_,_⟫)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))) (norm_nonneg _)

theorem frozen_floor (c : ContDiff ℝ ∞ F) (k : HasCompactSupport F)
    (e : Measurable E) (b : ∀ z, ‖E z‖ ≤ B) :
    Integrable (fun x => F x * ⟪x.1.2,E x.1.1⟫) ∧
    Integrable (fun x => ∑ i, pairedRotation i F x * ⟪axisVelocity i x.1.2,E x.1.1⟫) ∧
    (∫ x, F x * ⟪x.1.2,E x.1.1⟫) = 1/2 *
      ∫ x, ∑ i, pairedRotation i F x * ⟪axisVelocity i x.1.2,E x.1.1⟫ := by
  let A := fun i x => pairedRotation i F x * ⟪axisVelocity i x.1.2,E x.1.1⟫
  let D := fun i x => F x * pairedRotation i (pairedRotation i (coord (E x.1.1))) x
  have ai (i) : Integrable (A i) :=
    linear_int (pairedRotation_smooth c i).continuous (directional_compact k _) e b
      (axisVelocity_smooth (n:=∞) i).continuous
  have di (i) : Integrable (D i) := by
    unfold D
    simp_rw [coord_twice]
    have h := (axisVelocity_smooth (n:=∞) i).continuous
    exact linear_int (g:= fun p => axisVelocity i (axisVelocity i p)) c.continuous k e b (h.comp h)
  have t (i) : (∫ x, A i x + D i x) = 0 := by
    let G := fun z x => F x * pairedRotation i (coord (E z)) x
    have d z := pairedRotation_smooth (coord_smooth (E z)) i
    have eq : (fun x => pairedRotation i (G x.1.1) x) = fun x => A i x + D i x := by
      funext x
      unfold G A D
      rw [paired_mul i (c.differentiable (by simp)) ((d _).differentiable (by simp)),coord_rot]
    exact eq ▸ frozen_zero i G (fun z => (c.mul (d z)).of_le (by simp))
      (fun _ => k.mul_right) (by rw [eq]; exact (ai i).add (di i))
  have h : (∫ x, ∑ i, (A i x + D i x)) = 0 := by
    erw [integral_finsetSum _ (fun i _ => (ai i).add (di i))]
    exact Finset.sum_eq_zero fun i _ => t i
  have j := integrable_finsetSum Finset.univ (fun i _ => ai i)
  refine ⟨linear_int (g:=id) c.continuous k e b continuous_id,j,?_⟩
  simp_rw [Finset.sum_add_distrib] at h
  erw [integral_add j (integrable_finsetSum _ (fun i _ => di i))] at h
  have d (x) : ∑ i, D i x = -2 * (F x * ⟪x.1.2,E x.1.1⟫) := by
    unfold D
    rw [← Finset.mul_sum,coord_sum]
    ring
  simp_rw [d,integral_const_mul] at h
  unfold A at h
  linarith
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
