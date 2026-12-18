/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSBallScaling
public import PlasmaLean.Theory.Fields.ExteriorLine

/-!
# The quadratic order is attained (manuscript, Proposition 5.3, sharpness)

At a point `x₀` where `B ≠ 0`, `∇ · B = 0` and `∇q ≠ 0` (`q = |B|²`), there is one fixed affine
generator `ξ(x) = v + A(x − x₀)`, `|v| = 1`, and one quadratic potential `ψ` whose three errors
are `O(|x − x₀|²)` (`sharp_pair`, `sharp_ball`): `∇ · ξ = 0` exactly, and
`|B × ξ + ∇ψ|, |ξ · ∇|B|| ≤ C r²` on `B_r(x₀)` for all small `r`. So the order `ρ²` in
`QSRank.uniform_ball_estimate` cannot be improved (handoff brief, p. 6).

Construction (brief, p. 6): with `b = B(x₀)`, `J = DB(x₀)`, `g = ∇q(x₀)`, `H = D²q(x₀)`, choose
unit `v ⊥ g, ∇p(x₀)` and unit `n ⊥ b, g`, and put
`A₀ = (Jv) ⊗ b / |b|²`, `u = −Hv − A₀ᵀ g`, `A₁ = A₀ + g ⊗ u / |g|²`, `A = A₁ − (tr A₁) n ⊗ n`
(`(a ⊗ w) y = a (w · y)`). Then `A b = J v`, `Aᵀ g = −H v`, `tr A = 0` (`sharpA_apply_b`,
`inner_g_sharpA`, `divOp_sharpA`). Hence `ξ q` has zero first jet at `x₀`, and with
`F = B × ξ`, `curl F(x₀) = (tr A) b − (tr J) v + J v − A b = 0` (`curlOp_cross_affine`), so
`DF(x₀)` is symmetric and `ψ = −F₀ · y − ½ y · DF₀ y` gives `E = F − F₀ − DF₀ y = O(|y|²)`.
-/

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Metric Topology Filter
open scoped ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## Second-order Taylor bound -/

/-- **Taylor's theorem to second order.** A function `C²` at `x₀` differs from its tangent
approximation by `O(|x − x₀|²)`. -/
theorem taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    {x₀ : Space} (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ K ε : ℝ, 0 < ε ∧ ∀ x ∈ ball x₀ ε,
      ‖f x - f x₀ - fderiv ℝ f x₀ (x - x₀)‖ ≤ K * ‖x - x₀‖ ^ 2 := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x₀ := hf.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := hdf.exists_lipschitzOnWith
  have hev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (Filter.eventually_of_mem ht fun y hy => hy))
  refine ⟨K, ε, hε, fun x hx => ?_⟩
  set d := ‖x - x₀‖
  have hd : d < ε := by have := mem_ball.1 hx; rwa [dist_eq_norm] at this
  set g : Space → E := fun z => f z - fderiv ℝ f x₀ (z - x₀)
  have hs : closedBall x₀ d ⊆ ball x₀ ε := closedBall_subset_ball hd
  have hgd : ∀ z ∈ closedBall x₀ d, DifferentiableAt ℝ g z := fun z hz =>
    ((hεb z (hs hz)).1.differentiableAt (by norm_num)).sub
      ((fderiv ℝ f x₀).differentiableAt.comp z (differentiableAt_id.sub_const x₀))
  have hgb : ∀ z ∈ closedBall x₀ d, ‖fderiv ℝ g z‖ ≤ K * d := fun z hz => by
    have hfz : DifferentiableAt ℝ f z := (hεb z (hs hz)).1.differentiableAt (by norm_num)
    have e : fderiv ℝ g z = fderiv ℝ f z - fderiv ℝ f x₀ := by
      have h2 := (fderiv ℝ f x₀).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
      rw [show g = fun z => f z - ((fderiv ℝ f x₀) ∘ fun x => x - x₀) z from rfl]
      have h3 := hfz.hasFDerivAt.sub h2
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3.fderiv
    rw [e, ← dist_eq_norm]
    refine (hK.dist_le_mul z (hεb z (hs hz)).2 x₀ (mem_of_mem_nhds ht)).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact mem_closedBall_iff_norm.1 hz)
      K.2
  have hmv := (convex_closedBall x₀ d).norm_image_sub_le_of_norm_fderiv_le hgd hgb
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have e2 : g x - g x₀ = f x - f x₀ - fderiv ℝ f x₀ (x - x₀) := by
    simp only [g, sub_self, map_zero, sub_zero]; abel
  rw [e2] at hmv
  calc _ ≤ K * d * ‖x - x₀‖ := hmv
    _ = K * ‖x - x₀‖ ^ 2 := by ring

/-! ## Linear algebra -/

theorem key_expand (L : Space →L[ℝ] Space) (u : Space) :
    L u = u 0 • L (coordVec 0) + u 1 • L (coordVec 1) + u 2 • L (coordVec 2) := by
  conv_lhs => rw [show u = u 0 • coordVec 0 + u 1 • coordVec 1 + u 2 • coordVec 2 by
    ext i; fin_cases i <;> simp]
  simp only [map_add, map_smul]

theorem divOp_add (L₁ L₂ : Space →L[ℝ] Space) : divOp (L₁ + L₂) = divOp L₁ + divOp L₂ := by
  simp [divOp, Finset.sum_add_distrib]

theorem divOp_sub (L₁ L₂ : Space →L[ℝ] Space) : divOp (L₁ - L₂) = divOp L₁ - divOp L₂ := by
  simp [divOp, Finset.sum_sub_distrib]

theorem divOp_smul (c : ℝ) (L : Space →L[ℝ] Space) : divOp (c • L) = c * divOp L := by
  simp [divOp, Finset.mul_sum]

/-- The trace of `a ⊗ w`, `y ↦ (w · y) a`, is `w · a`. -/
theorem divOp_smulRight (w a : Space) : divOp ((innerSL ℝ w).smulRight a) = ⟪w, a⟫ := by
  simp [divOp, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- A unit vector orthogonal to two given vectors. -/
theorem exists_unit_orth (a c : Space) : ∃ n : Space, ‖n‖ = 1 ∧ ⟪n, a⟫ = 0 ∧ ⟪n, c⟫ = 0 := by
  let T : Space →ₗ[ℝ] ℝ × ℝ := (innerₛₗ ℝ a).prod (innerₛₗ ℝ c)
  have hT : LinearMap.ker T ≠ ⊥ := T.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  have hw' : T w = 0 := hw
  have h1 : ⟪a, w⟫ = 0 := by simpa [T] using congrArg Prod.fst hw'
  have h2 : ⟪c, w⟫ = 0 := by simpa [T] using congrArg Prod.snd hw'
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [inner_smul_left, real_inner_comm, h1, mul_zero]
  · rw [inner_smul_left, real_inner_comm, h2, mul_zero]

/-- **The curl of `B × ξ` at a point**, for `DB = J`, `Dξ = A`, `B = b`, `ξ = v`:
`(tr A) b − (tr J) v + J v − A b`. -/
theorem curlOp_cross_affine (J A : Space →L[ℝ] Space) (b v : Space) :
    curlOp ((crossBilinear b).comp A + (crossBilinear.flip v).comp J) =
      divOp A • b - divOp J • v + J v - A b := by
  rw [key_expand J v, key_expand A b]
  ext i
  fin_cases i <;>
    simp [curlOp, divOp, crossBilinear_apply, cross, crossProduct, Fin.sum_univ_three] <;> ring

/-! ## The linear map `A` -/

section Construction

variable (b g v n : Space) (J H : Space →L[ℝ] Space)

/-- `u = −Hv − A₀ᵀ g` with `A₀ᵀ g = ((Jv · g) / |b|²) b`. -/
def sharpU : Space := -(H v) - (⟪J v, g⟫ / ‖b‖ ^ 2) • b

/-- `tr A₁ = (b · Jv)/|b|² + (u · g)/|g|²`. -/
def sharpTr : ℝ := ⟪b, J v⟫ / ‖b‖ ^ 2 + ⟪sharpU b g v J H, g⟫ / ‖g‖ ^ 2

/-- `A = (Jv) ⊗ b/|b|² + g ⊗ u/|g|² − (tr A₁) n ⊗ n`. -/
def sharpA : Space →L[ℝ] Space :=
  (‖b‖ ^ 2)⁻¹ • (innerSL ℝ b).smulRight (J v) +
    (‖g‖ ^ 2)⁻¹ • (innerSL ℝ (sharpU b g v J H)).smulRight g -
    sharpTr b g v J H • (innerSL ℝ n).smulRight n

theorem sharpA_apply (y : Space) :
    sharpA b g v n J H y = (⟪b, y⟫ / ‖b‖ ^ 2) • J v + (⟪sharpU b g v J H, y⟫ / ‖g‖ ^ 2) • g -
      (sharpTr b g v J H * ⟪n, y⟫) • n := by
  simp only [sharpA, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]
  congr 2 <;> ring_nf

variable {b g v n J H}

/-- `A b = J v`, using `u · b = −(Hv · b + Jv · g) = 0`. -/
theorem sharpA_apply_b (hb : b ≠ 0) (hv : ⟪H v, b⟫ + ⟪J v, g⟫ = 0) (hnb : ⟪n, b⟫ = 0) :
    sharpA b g v n J H b = J v := by
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  have hub : ⟪sharpU b g v J H, b⟫ = 0 := by
    rw [sharpU, inner_sub_left, inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
    linarith
  rw [sharpA_apply, real_inner_self_eq_norm_sq, div_self hb2, one_smul, hub, zero_div,
    zero_smul, add_zero, hnb, mul_zero, zero_smul, sub_zero]

/-- `Aᵀ g = −H v`. -/
theorem inner_g_sharpA (hb : b ≠ 0) (hg : g ≠ 0) (hng : ⟪n, g⟫ = 0) (h : Space) :
    ⟪g, sharpA b g v n J H h⟫ = -⟪H v, h⟫ := by
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hb)
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  rw [sharpA_apply]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, sharpU, inner_sub_left,
    inner_neg_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  rw [real_inner_comm n g, hng]
  simp only [real_inner_comm]
  field_simp
  ring

/-- `tr A = 0`. -/
theorem divOp_sharpA (hn : ‖n‖ = 1) : divOp (sharpA b g v n J H) = 0 := by
  rw [sharpA, divOp_sub, divOp_add, divOp_smul, divOp_smul, divOp_smul, divOp_smulRight,
    divOp_smulRight, divOp_smulRight, real_inner_self_eq_norm_sq, hn, sharpTr]
  ring

end Construction

/-! ## The sharp pair -/

theorem sharp_alg {a K₁ K₂ t β bn : ℝ} (hbn : 0 < bn) (hβ : bn / 2 < β) (ht : 0 ≤ t)
    (ha : |a| ≤ |K₂| * t) : |a| ≤ (|K₁| + 2 * |K₂| / bn) * t * (2 * β) := by
  have hβ0 : 0 < β := by linarith
  have hκ : |K₂| ≤ 2 * |K₂| / bn * β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hbn]
    nlinarith [abs_nonneg K₂]
  have h1 := mul_nonneg (mul_nonneg (abs_nonneg K₁) ht) hβ0.le
  have h2 : 0 ≤ 2 * |K₂| / bn * β * t :=
    mul_nonneg (mul_nonneg (by positivity) hβ0.le) ht
  have h3 : |K₂| * t ≤ 2 * |K₂| / bn * β * t := mul_le_mul_of_nonneg_right hκ ht
  nlinarith

/-- **Sharpness of Proposition 5.3.** If `B` is smooth near `x₀` with `B(x₀) ≠ 0`,
`(∇ · B)(x₀) = 0` and `∇q(x₀) ≠ 0`, there are a unit vector `v`, a linear map `A`, a quadratic
`ψ` and `C, r₁ > 0` such that the affine generator `ξ(x) = v + A(x − x₀)` has, on `B_{r₁}(x₀)`,
`∇ · ξ = 0`, `|B × ξ + ∇ψ| ≤ C |x − x₀|²` and `|ξ · ∇|B|| ≤ C |x − x₀|²`. -/
theorem sharp_pair {B : Space → Space} {x₀ : Space} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB : ContDiffOn ℝ ∞ B (ball x₀ R₀)) (hB0 : B x₀ ≠ 0) (hdiv : fieldDiv B x₀ = 0)
    (hg0 : gradient (qB B) x₀ ≠ 0) :
    ∃ (v : Space) (A : Space →L[ℝ] Space) (ψ : Space → ℝ) (C r₁ : ℝ), ‖v‖ = 1 ∧ 0 < r₁ ∧
      ∀ x ∈ ball x₀ r₁, fieldDiv (fun y => v + A (y - x₀)) x = 0 ∧
        ‖errE B (fun y => v + A (y - x₀)) ψ x‖ ≤ C * ‖x - x₀‖ ^ 2 ∧
        |fderiv ℝ (fun y => ‖B y‖) x (v + A (x - x₀))| ≤ C * ‖x - x₀‖ ^ 2 := by
  have hnhds : ball x₀ R₀ ∈ 𝓝 x₀ := ball_mem_nhds x₀ hR₀
  set b := B x₀ with hbdef
  set J := fderiv ℝ B x₀ with hJdef
  have hq := contDiffOn_qB_infty hB
  have hgq := contDiffOn_gradient_infty isOpen_ball hq
  set g := gradient (qB B) x₀ with hgdef
  set H := fderiv ℝ (gradient (qB B)) x₀ with hHdef
  have hH : IsSelfAdjoint H :=
    isSelfAdjoint_fderiv_gradient ((hq.contDiffAt hnhds).of_le (by simp))
  have hHsym : ∀ x y : Space, ⟪H x, y⟫ = ⟪x, H y⟫ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hH.adjoint_eq]
  -- the unit vectors
  obtain ⟨v, hv1, hvg, hvw⟩ := exists_unit_orth g (H b + ContinuousLinearMap.adjoint J g)
  have hvp : ⟪H v, b⟫ + ⟪J v, g⟫ = 0 := by
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, ← hHsym] at hvw
    linarith
  obtain ⟨n, hn1, hnb, hng⟩ := exists_unit_orth b g
  set A := sharpA b g v n J H with hAdef
  have hAb : A b = J v := sharpA_apply_b hB0 hvp hnb
  have hAg : ∀ h, ⟪g, A h⟫ = -⟪H v, h⟫ := inner_g_sharpA hB0 hg0 hng
  have hAtr : divOp A = 0 := divOp_sharpA hn1
  set ξ : Space → Space := fun y => v + A (y - x₀) with hξdef
  have hξd : ∀ x, HasFDerivAt ξ A x := fun x => by
    have h := (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).const_add v
    rwa [ContinuousLinearMap.comp_id] at h
  have hξc : ContDiff ℝ ∞ ξ := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hξ0 : ξ x₀ = v := by simp [ξ]
  -- `ξ q` has zero first jet
  set f₂ : Space → ℝ := fun x => ⟪gradient (qB B) x, ξ x⟫ with hf₂
  have hf₂c : ContDiffAt ℝ 2 f₂ x₀ :=
    ((hgq.contDiffAt hnhds).of_le (by simp)).inner ℝ (hξc.contDiffAt.of_le (by simp))
  have hgqd : HasFDerivAt (gradient (qB B)) H x₀ :=
    ((hgq.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  have hf₂d : fderiv ℝ f₂ x₀ = 0 := by
    rw [(hgqd.inner ℝ (hξd x₀)).fderiv]
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply, hξ0]
    rw [hAg, hHsym, real_inner_comm v (H h)]
    ring
  have hf₂0 : f₂ x₀ = 0 := by simp only [f₂, hξ0]; rw [real_inner_comm]; exact hvg
  obtain ⟨K₂, ε₂, hε₂, hK₂⟩ := taylor_two hf₂c
  -- `F = B × ξ` has a symmetric derivative at `x₀`
  have hBd : HasFDerivAt B J x₀ := ((hB.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  set F : Space → Space := fun x => crossBilinear (B x) (ξ x) with hF
  have hFc : ContDiffAt ℝ 2 F x₀ :=
    ((crossBilinear.contDiff.contDiffAt.comp x₀ ((hB.contDiffAt hnhds).of_le (by simp))).clm_apply
      (hξc.contDiffAt.of_le (by simp)))
  set S := fderiv ℝ F x₀ with hSdef
  have hS : S = (crossBilinear b).comp A + (crossBilinear.flip v).comp J := by
    rw [hSdef, (crossBilinear.hasFDerivAt_of_bilinear hBd (hξd x₀)).fderiv, hξ0]
    ext h : 1
    simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, hbdef]
  have hcurl : curlOp S = 0 := by
    rw [hS, curlOp_cross_affine, hAtr, hAb]
    have hJ : divOp J = 0 := hdiv
    rw [hJ]
    simp
  have hSsym := (PoleJet.curlOp_eq_zero_iff_inner S).1 hcurl
  obtain ⟨K₁, ε₁, hε₁, hK₁⟩ := taylor_two hFc
  -- the potential
  set ψ : Space → ℝ := fun x => -⟪F x₀, x - x₀⟫ - (1 / 2) * ⟪x - x₀, S (x - x₀)⟫ with hψdef
  have hψg : ∀ x, gradient ψ x = -F x₀ - S (x - x₀) := fun x => by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hid : HasFDerivAt (fun x : Space => x - x₀) (ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hlin : HasFDerivAt (fun x => ⟪F x₀, x - x₀⟫) (innerSL ℝ (F x₀)) x := by
      have h := (innerSL ℝ (F x₀)).hasFDerivAt.comp x hid
      rwa [ContinuousLinearMap.comp_id] at h
    have hquad := hid.inner ℝ (S.hasFDerivAt.comp x hid)
    refine (hlin.neg.sub (hquad.const_mul (1 / 2))).congr_fderiv ?_
    ext h
    simp only [sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, toDual_apply_apply, Function.comp_apply]
    have e2 : ⟪x - x₀, S h⟫ = ⟪S (x - x₀), h⟫ :=
      (real_inner_comm (S h) (x - x₀)).trans (hSsym h (x - x₀))
    have e3 : ⟪h, S (x - x₀)⟫ = ⟪S (x - x₀), h⟫ := real_inner_comm _ _
    have e4 : ⟪-F x₀ - S (x - x₀), h⟫ = -⟪F x₀, h⟫ - ⟪S (x - x₀), h⟫ := by
      rw [inner_sub_left, inner_neg_left]
    rw [e2, e3, e4]
    ring
  -- `B` stays away from zero
  have hBc : ContinuousAt (fun x => ‖B x‖) x₀ :=
    (hB.continuousOn.continuousAt hnhds).norm
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hB0
  obtain ⟨ε₃, hε₃, hε₃b⟩ := Metric.eventually_nhds_iff_ball.1
    (hBc.eventually (lt_mem_nhds (half_lt_self hb0)))
  set r₁ := min (min ε₁ ε₂) (min ε₃ R₀)
  have hr₁ : 0 < r₁ := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hR₀)
  refine ⟨v, A, ψ, |K₁| + 2 * |K₂| / ‖b‖, r₁, hv1, hr₁, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [fieldDiv, (hξd x).fderiv]; exact hAtr
  · have hx1 : x ∈ ball x₀ ε₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have e : errE B ξ ψ x = F x - F x₀ - S (x - x₀) := by
      rw [errE, hψg x]; simp only [F, crossBilinear_apply]; abel
    change ‖errE B ξ ψ x‖ ≤ _
    rw [e]
    refine (hK₁ x hx1).trans ?_
    have h2 : 0 ≤ 2 * |K₂| / ‖b‖ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K₁]) (sq_nonneg _)
  · have hx2 : x ∈ ball x₀ ε₂ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
    have hx3 : x ∈ ball x₀ ε₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
    have hxR : x ∈ ball x₀ R₀ := ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
    have hBx : ‖b‖ / 2 < ‖B x‖ := hε₃b x hx3
    have hBx0 : B x ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hBx)
    have hBxd : DifferentiableAt ℝ B x :=
      (hB.contDiffAt (isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
    have hal : along ξ (qB B) x = f₂ x := by
      simp only [along, f₂, gradient, toDual_symm_apply]
    have hq := along_qB_eq (ξ := ξ) hBxd hBx0
    rw [hal] at hq
    have hf := hK₂ x hx2
    rw [hf₂0, hf₂d, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs] at hf
    change |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ _
    have hpos : 0 < 2 * ‖B x‖ := by linarith
    have heq : fderiv ℝ (fun y => ‖B y‖) x (ξ x) = f₂ x / (2 * ‖B x‖) := by
      rw [hq]; field_simp
    rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact sharp_alg hb0 hBx (sq_nonneg _)
      (hf.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) (sq_nonneg _)))

/-- **Sharpness of Proposition 5.3 on balls.** With the pair of `sharp_pair`, the generator has
`|ξ(x₀)| = 1`, is `‖A‖`-Lipschitz, and its three errors are at most `C r²` on `B_r(x₀)` for every
`0 < r ≤ r₁`. -/
theorem sharp_ball {B : Space → Space} {x₀ : Space} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hB : ContDiffOn ℝ ∞ B (ball x₀ R₀)) (hB0 : B x₀ ≠ 0) (hdiv : fieldDiv B x₀ = 0)
    (hg0 : gradient (qB B) x₀ ≠ 0) :
    ∃ (v : Space) (A : Space →L[ℝ] Space) (ψ : Space → ℝ) (C r₁ : ℝ), 0 < r₁ ∧
      ‖(fun y => v + A (y - x₀)) x₀‖ = 1 ∧ LipschitzWith ‖A‖₊ (fun y => v + A (y - x₀)) ∧
      ∀ r, 0 < r → r ≤ r₁ → ∀ x ∈ ball x₀ r,
        |fieldDiv (fun y => v + A (y - x₀)) x| ≤ C * r ^ 2 ∧
        ‖errE B (fun y => v + A (y - x₀)) ψ x‖ ≤ C * r ^ 2 ∧
        |fderiv ℝ (fun y => ‖B y‖) x (v + A (x - x₀))| ≤ C * r ^ 2 := by
  obtain ⟨v, A, ψ, C, r₁, hv, hr₁, h⟩ := sharp_pair hR₀ hB hB0 hdiv hg0
  refine ⟨v, A, ψ, |C|, r₁, hr₁, by simpa using hv, ?_, fun r hr hrr x hx => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact A.le_opNorm _
  · have hx' : x ∈ ball x₀ r₁ := ball_subset_ball hrr hx
    obtain ⟨h1, h2, h3⟩ := h x hx'
    have hd : ‖x - x₀‖ ^ 2 ≤ r ^ 2 := by
      have := (mem_ball_iff_norm.1 hx).le
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have hC : C * ‖x - x₀‖ ^ 2 ≤ |C| * r ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hd (abs_nonneg C))
    refine ⟨?_, h2.trans hC, h3.trans hC⟩
    rw [h1, abs_zero]; positivity

end PlasmaLean.Fields.QSRank
