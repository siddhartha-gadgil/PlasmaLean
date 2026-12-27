/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakCross

/-! # Uniform weak boundary loads with explicit dependence on first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields CoilControl

open Real MeasureTheory CurvedFace CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

/-- Pointwise version of the angular product estimate with prescribed bound M. -/
private theorem product_estimate {r : Plane → ℝ} (cr : ContDiff ℝ 1 r) {M : ℝ}
    (F : ℝ → Plane → ℂ) (cf : ContDiff ℝ 1 (Function.uncurry F))
    (p : BoxPoint) (hu : ‖r p.2‖ ≤ M) (hb : ‖fderiv ℝ r p.2‖ ≤ M) :
    angularDensity (fun x : BoxPoint => r x.2 * (F x.1 x.2).re) p ≤
      6 * M^2 * boxFirst F p := by
  let L := Complex.reCLM
  have hl : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun z => by simpa [L] using Complex.abs_re_le_norm z
  let u : BoxPoint → ℝ := r ∘ Prod.snd
  let v := L ∘ Function.uncurry F
  have du := ((cr.differentiable one_ne_zero p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt)
  have dv := L.hasFDerivAt.comp p (cf.differentiable one_ne_zero p).hasFDerivAt
  have hv : ‖v p‖ ≤ ‖F p.1 p.2‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  have pm := (norm_nonneg _).trans hu
  have bound (w : BoxPoint) (hw : ‖w.2‖ ≤ 1) :
      (fderiv ℝ (u*v) p w)^2 ≤
      2*M^2*(‖fderiv ℝ (Function.uncurry F) p w‖^2 + ‖F p.1 p.2‖^2) := by
    have bu : ‖fderiv ℝ u p w‖ ≤ M := by
      unfold u
      rw [du.fderiv]
      exact ((fderiv ℝ r p.2).le_opNorm w.2).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans hb)
    have bv : ‖fderiv ℝ v p w‖ ≤ ‖fderiv ℝ (Function.uncurry F) p w‖ := by
      unfold v
      rw [dv.fderiv]
      exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
    rw [← sq_abs,← Real.norm_eq_abs,
      fderiv_mul (show DifferentiableAt ℝ u p from du.differentiableAt)
        (show DifferentiableAt ℝ v p from dv.differentiableAt),
      add_apply]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    simp only [smul_apply,norm_smul]
    apply (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_mul hu bv (norm_nonneg _) pm)
        (mul_le_mul hv bu (norm_nonneg _) (norm_nonneg _))) 2).trans
    nlinarith only [sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p w‖ - ‖F p.1 p.2‖*M)]
  unfold boxFirst
  apply (add_le_add (add_le_add (bound (1,0) (by simp))
    (bound (0,1,0) (by simp [Prod.norm_def]))) (bound (0,0,1) (by simp [Prod.norm_def]))).trans
  nlinarith only [sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (1,0)‖),
    sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (0,1,0)‖),
    sq_nonneg (M*‖fderiv ℝ (Function.uncurry F) p (0,0,1)‖)]


/-- Uniform extension for all periodic multipliers, with cost quadratic in
the angular first derivative bound. -/
theorem CurvedFace.uniform_fourier_cutoff (i : CurvedFace) {K : Set Space} (ck : IsClosed K)
    (off : Disjoint K (range i.toTestFace.map)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ)
      (r : Plane → ℝ) (M : ℝ), ContDiff ℝ 2 r → Periodic r →
      (∀ q ∈ angularCell, ‖r q‖ ≤ M ∧ ‖fderiv ℝ r q‖ ≤ M) →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∀ x ∈ K, f x = 0) ∧
        (∀ q, f (i.toTestFace.map q) = r q * (facePoly S a q).re) ∧
        dirichlet f ≤ C * M^2 * modeMass S a := by
  obtain ⟨ρ,A,pρ,pA,ext⟩ := i.tube_dirichlet ck off
  obtain ⟨B,pB,flat⟩ := Frequency.flat_collar pρ
  refine ⟨A * (6 * ((2*π)^2 * B)),by positivity,?_⟩
  intro S a r M cr pr bd
  let D := 6 * M^2
  have pD : 0 ≤ D := by unfold D; positivity
  let L := Complex.reCLM
  obtain ⟨F,e,c,per,van,ig,h⟩ := flat S a
  let u : BoxPoint → ℝ := fun p => r p.2 * L (F p.1 p.2)
  have cu : ContDiff ℝ 2 u :=
    (cr.comp contDiff_snd).mul (L.contDiff.comp (c.of_le (by simp)))
  have pu (t : ℝ) : Periodic (fun q => u (t,q)) := by
    constructor
    · intro x y
      simp only [u,pr.first,(per t).1]
    · intro x y
      simp only [u,pr.second,(per t).2]
  obtain ⟨f,cf,kf,zf,ef,b⟩ := ext u cu pu (fun t ht q => by simp [u,van t ht])
  refine ⟨f,cf,kf,zf,fun q => by rw [ef]; simp [u,e,L],b.trans ?_⟩
  have cf₁ : ContDiff ℝ 1 (Function.uncurry F) := c.of_le (by simp)
  have cp := compact_cellBand ρ
  have est : (∫ p in cellBand ρ, angularDensity u p) ≤
      D * ∫ p in cellBand ρ, boxFirst F p := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((angularDensity_cont cu).continuousOn.integrableOn_compact cp)
      ((continuous_const.mul (boxFirst_continuous cf₁)).continuousOn.integrableOn_compact cp)
      cp.measurableSet
    exact fun p hp => product_estimate (cr.of_le (by norm_num)) F cf₁ p (bd _ hp.2).1 (bd _ hp.2).2
  rw [show A * (6 * ((2*π)^2 * B)) * M^2 * modeMass S a =
      A * (D * ((2*π)^2 * (B * modeMass S a))) by unfold D; ring]
  exact mul_le_mul_of_nonneg_left (est.trans (mul_le_mul_of_nonneg_left
    ((box_cylinder_le cf₁ ig ρ).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))) pD)) pA.le

/-- Uniform extension for all periodic multipliers, with cost quadratic in
the angular first derivative bound. -/
theorem CurvedFace.uniform_fourier_lift (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ)
      (r : Plane → ℝ) (M : ℝ), ContDiff ℝ 2 r → Periodic r →
      (∀ q ∈ angularCell, ‖r q‖ ≤ M ∧ ‖fderiv ℝ r q‖ ≤ M) →
      ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
        (∀ q, f (j.toTestFace.map q) = 0) ∧
        (∀ q, f (i.toTestFace.map q) = r q * (facePoly S a q).re) ∧
        dirichlet f ≤ C * M^2 * modeMass S a := by
  have ck : IsClosed (range j.toTestFace.map) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨C,p,h⟩ := i.uniform_fourier_cutoff ck off
  refine ⟨C,p,?_⟩
  intro S a r M cr pr bd
  obtain ⟨f,cf,kf,z,e,b⟩ := h S a r M cr pr bd
  exact ⟨f,cf,kf,fun q => z _ (mem_range_self q),e,b⟩

end PlasmaLean.Circular.Construction.Flow.Persist

namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields Forms MeasureTheory Real Construction.Flow Construction.Flow.Persist
open scoped RealInnerProductSpace

/-- Components of the normal cross field in the angular chart. -/
def normalCross (i : CurvedFace) (B : Space → Space) (k : Fin 3) (q : AnglePoint) :=
  cross (i.N q) (B (i.toTestFace.map q)) k

/-- The constant depends on the domains, uniformly over tangential fields
whose normal cross components have the indicated first derivative bounds. -/
theorem WeakCross.uniform {i j : CurvedFace} {U : Set Space} (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Space → Space) (M : ℝ),
      ContDiff ℝ 2 (B ∘ i.toTestFace.map) →
      (∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0) →
      (∀ k q, q ∈ angularCell → ‖normalCross i B k q‖ ≤ M ∧
        ‖fderiv ℝ (normalCross i B k) q‖ ≤ M) →
      ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : AnglePoint → ℝ),
      (∀ q, facePoly S a q = (h q : ℂ)) →
      ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u →
      shapeWork i B h (gradient u) ^ 2 ≤ C * M^2 * modeMass S a *
        (∫ x in U, ‖gradient u x‖^2) := by
  obtain ⟨C,pC,lift⟩ := i.uniform_fourier_lift j off
  refine ⟨9*C,by positivity,?_⟩
  intro B M cb tan bd S a h rep u cu ku
  have cr (k) : ContDiff ℝ 2 (normalCross i B k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      ((crossBilinear.contDiff.comp i.normal_analytic.contDiff).clm_apply cb)
  have pr (k) : Periodic (normalCross i B k) := by
    have e (t) (p : ∀ q, i.toTestFace.map (q+t) = i.toTestFace.map q) (q) :
        normalCross i B k (q+t) = normalCross i B k q := by simp only [normalCross,i.per t p,p]
    constructor
    · intro x y
      simpa using e (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using e (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  choose Z cz kz van tr b using fun k => lift S a _ M (cr k) (pr k) (bd k)
  have ch : Continuous h := by
    simpa only [Function.comp_def,rep,Complex.ofReal_re] using
      Complex.continuous_re.comp (facePoly_cont S a)
  apply (weak.bound cb.continuous tan ch cz kz van
    (fun k q => by rw [tr,rep,Complex.ofReal_re,mul_comm]; rfl) cu ku).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  have t := Finset.sum_le_sum (s := Finset.univ) (fun k _ => b k)
  rw [Finset.sum_const] at t
  norm_num at t
  linarith

end PlasmaLean.Circular.CoilControl.SmoothBoundary
