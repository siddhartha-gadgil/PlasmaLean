/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeSpecies
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Zero mean of the kinetic commutator with bounded measurable fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Kernel.Local.Reaction Planar Average Fields.QSRank
open scoped ContDiff

def velocityField (e : ℝ) (E B : ℝ → Space) (i : Fin 6) (y : Y) : Y :=
  (V (masses i) y.2 2, force e (E y.1) (B y.1) i y.2)

open Vacuum Collision

private theorem trace_formula (L : Space →L[ℝ] Space) :
    divOp L = LinearMap.trace ℝ Space (L : Space →ₗ[ℝ] Space) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [divOp, Matrix.trace, LinearMap.toMatrix_apply]

theorem reflected_force_div (e : ℝ) (E B : Space) (i : Fin 6) (a q p : Space) :
    fieldDiv (fun y => a - force e E B i (q-y)) p = 0 := by
  have hm := masses_pos i
  have u := ((V_smooth hm).differentiable (by simp) (q-p)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜:=ℝ) p).const_sub q)
  have g := ((((crossBilinear.flip B).hasFDerivAt.comp p u).const_add E).const_smul
    (charges e i)).const_sub a
  let A := (crossBilinear.flip B).toLinearMap
  let d := (fderiv ℝ (fun x => (H (masses i) x)⁻¹) (q-p)).toLinearMap
  have b : (fderiv ℝ (fun y => a - force e E B i (q-y)) p).toLinearMap =
      charges e i • ((H (masses i) (q-p))⁻¹ • A + d.smulRight (A (q-p))) := by
    erw [g.fderiv]
    apply LinearMap.ext
    intro w
    simp [velocity_deriv hm,d,A]
  have tr : LinearMap.trace ℝ Space A = 0 := by
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Space)]
    exact Finset.sum_eq_zero fun j _ => inner_cross_left_self _ _
  have dr : d (A (q-p)) = 0 := radial_zero hm _ _
  rw [fieldDiv,trace_formula,b,map_smul,map_add,map_smul,LinearMap.trace_smulRight,tr,dr]
  simp

variable {k : Y → ℝ} (c : ContDiff ℝ 1 k) (s : HasCompactSupport k)
include c s

theorem momentum_zero (e : ℝ) (E B : Space) (i : Fin 6) (a q : Space) (z : ℝ) :
    (∫ p, fderiv ℝ k (z,p) (0,a - force e E B i (q-p))) = 0 := by
  let F := fun p => a - force e E B i (q-p)
  have ck : ContDiff ℝ 1 (fun p => k (z,p)) := c.comp (contDiff_const.prodMk contDiff_id)
  have sk : HasCompactSupport (fun p => k (z,p)) := by
    apply HasCompactSupport.of_support_subset_isCompact (s.isCompact.image continuous_snd)
    exact fun p h => ⟨(z,p),subset_tsupport _ h,rfl⟩
  have cf : ContDiff ℝ 1 F := by
    have j : ContDiff ℝ 1 (V (masses i)) := (V_smooth (masses_pos i)).of_le (by simp)
    have l : ContDiff ℝ 1 (fun p => cross (V (masses i) (q-p)) B) :=
      (crossBilinear.flip B).contDiff.comp (j.comp (contDiff_const.sub contDiff_id))
    unfold F force
    fun_prop
  refine Eq.trans ?_ (integral_fieldDiv_eq_zero (ck.smul cf) sk.smul_right)
  apply integral_congr_ae
  filter_upwards with p
  erw [fieldDiv_smul (ck.differentiable one_ne_zero p) (cf.differentiable one_ne_zero p),
    reflected_force_div,mul_zero,add_zero]
  have g := ((c.differentiable one_ne_zero (z,p)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜:=ℝ) z p).prodMk (hasFDerivAt_id (𝕜:=ℝ) p)))
  unfold along
  erw [g.fderiv]
  rfl

theorem normal_zero (p : Space) (v : ℝ) :
    (∫ z : ℝ, fderiv ℝ k (z,p) (v,0)) = 0 := by
  let f := fun z => k (z,p)
  have ck : ContDiff ℝ 1 f := c.comp (contDiff_id.prodMk contDiff_const)
  have sk : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (s.isCompact.image continuous_fst)
    exact fun z h => ⟨(z,p),subset_tsupport _ h,rfl⟩
  have j : Integrable (fderiv ℝ f) := (ck.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (sk.fderiv ℝ)
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ => (1:ℝ)) (g:=f) (v:=v) (by simp)
    (by simpa using j.apply_continuousLinearMap v)
    (by simpa using ck.continuous.integrable_of_hasCompactSupport sk)
    (fun _ _ => differentiableAt_const _) (fun x _ => ck.differentiable one_ne_zero x)
  have l' : (∫ z, fderiv ℝ f z v) = 0 := by simpa using l
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) l'
  have g := ((c.differentiable one_ne_zero (z,p)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜:=ℝ) z).prodMk (hasFDerivAt_const (𝕜:=ℝ) p z)))
  unfold f
  erw [g.fderiv]
  rfl

private theorem derivative_integrable {W : Y → Y} (m : Measurable W) {A : ℝ}
    (l : ∀ y, ‖W y‖ ≤ A) : Integrable (fun u => fderiv ℝ k u (W u)) := by
  have i : Integrable (fderiv ℝ k) :=
    (c.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (s.fderiv ℝ)
  have a : Measurable (fun u => fderiv ℝ k u (W u)) :=
    (show Continuous (fun y : (Y →L[ℝ] ℝ) × Y => y.1 y.2) by fun_prop).measurable.comp
      ((c.continuous_fderiv one_ne_zero).measurable.prodMk m)
  refine (i.norm.mul_const A).mono' a.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  exact ((fderiv ℝ k y).le_opNorm (W y)).trans
    (mul_le_mul_of_nonneg_left (l y) (norm_nonneg _))

variable (e : ℝ) {E B : ℝ → Space} (i : Fin 6) {A : ℝ}

omit c s in
theorem velocity_meas (m : Measurable E) (n : Measurable B) :
    Measurable (velocityField e E B i) := by
  have a := (V_smooth (masses_pos i)).continuous
  have j := (show Continuous (fun u : Space × Space => cross u.1 u.2) from
    (crossBilinear.continuous.comp continuous_fst).clm_apply continuous_snd).measurable
  exact (((PiLp.continuous_apply 2 _ 2).comp a).measurable.comp measurable_snd).prodMk
    ((measurable_const (a:=charges e i)).smul ((m.comp measurable_fst).add (j.comp
      ((a.measurable.comp measurable_snd).prodMk (n.comp measurable_fst)))))

omit c s in
theorem velocity_bound (a : ∀ x, ‖E x‖ ≤ A) (b : ∀ x, ‖B x‖ ≤ A) (y : Y) :
    ‖velocityField e E B i y‖ ≤ max 1 (‖charges e i‖ * (A+A)) := by
  have v := V_bound (masses_pos i) y.2
  apply max_le_max ((PiLp.norm_apply_le _ _).trans v)
  change ‖charges e i • (E y.1 + cross (V (masses i) y.2) (B y.1))‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (a _) ((norm_cross_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) v).trans (b _))))) (norm_nonneg _)

/-- The reflected translation difference has zero mean, even when the electric and
magnetic fields have only bounded measurable dependence on the normal variable. -/
theorem commutator_zero (m : Measurable E) (n : Measurable B)
    (a : ∀ z, ‖E z‖ ≤ A) (b : ∀ z, ‖B z‖ ≤ A) (x : Y) :
    Integrable (fun u => fderiv ℝ k u (velocityField e E B i x - velocityField e E B i (x-u))) ∧
    (∫ u, fderiv ℝ k u (velocityField e E B i x - velocityField e E B i (x-u))) = 0 := by
  let D := fun u : Y => velocityField e E B i x - velocityField e E B i (x-u)
  let H := max 1 (‖charges e i‖ * (A+A))
  have M : Measurable D := measurable_const.sub
    ((velocity_meas e i m n).comp (measurable_const.sub measurable_id))
  have A₀ : 0 ≤ H+H := by unfold H; positivity
  have G (u : Y) : ‖D u‖ ≤ H+H :=
    (norm_sub_le _ _).trans (add_le_add (velocity_bound e i a b _) (velocity_bound e i a b _))
  refine ⟨derivative_integrable c s M G,?_⟩
  let J := fun u : Y => ((D u).1,(0:Space))
  let K := fun u : Y => ((0:ℝ),(D u).2)
  have j : Integrable (fun u => fderiv ℝ k u (J u)) :=
    derivative_integrable (A:=H+H) c s (M.fst.prodMk measurable_const)
      (fun u => max_le ((norm_fst_le (D u)).trans (G u)) (by simpa [J] using A₀))
  have l : Integrable (fun u => fderiv ℝ k u (K u)) :=
    derivative_integrable (A:=H+H) c s (measurable_const.prodMk M.snd)
      (fun u => max_le (by simpa [K] using A₀) ((norm_snd_le (D u)).trans (G u)))
  have h : ∀ u, fderiv ℝ k u (D u) = fderiv ℝ k u (J u) + fderiv ℝ k u (K u) := by
    intro u
    rw [← map_add]
    simp [J,K]
  change (∫ u, fderiv ℝ k u (D u)) = 0
  rw [funext h,integral_add j l]
  change (∫ u, fderiv ℝ k u (J u) ∂(volume : Measure ℝ).prod volume) +
    (∫ u, fderiv ℝ k u (K u) ∂(volume : Measure ℝ).prod volume) = 0
  rw [integral_prod_symm _ j,integral_prod _ l]
  have h₁ (p : Space) : (∫ z, fderiv ℝ k (z,p) (J (z,p))) = 0 :=
    normal_zero c s p ((D (0,p)).1)
  have h₂ (z : ℝ) : (∫ p, fderiv ℝ k (z,p) (K (z,p))) = 0 :=
    momentum_zero c s e (E (x.1-z)) (B (x.1-z)) i (velocityField e E B i x).2 x.2 z
  simp_rw [h₁,h₂,integral_zero,add_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
