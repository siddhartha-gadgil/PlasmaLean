/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSContinuation
public import PlasmaLean.Theory.Fields.LieGradient
public import PlasmaLean.Theory.Fields.FieldDerivative
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Approximate weak quasisymmetry on a fixed ball

Source: *Exterior rigidity* paper (`PaperMorphism/paper/exterior_rigidity.tex`), Remark
[ball]. For a field `B` put `q = |B|²`, `p = B · ∇q`, `w = B · ∇p`, and let `M` be the matrix
with rows `∇q, ∇p, ∇w` (so `det M = R(B)`, `rankForm`). For a candidate generator `ξ` and
potential `ψ` the three errors are

`d = ∇ · ξ`, `E = B × ξ + ∇ψ`, `h = ξ · ∇|B|`.

## Results

* `integral_fieldDiv_eq_zero`: `∫ ∇ · Y = 0` for a compactly supported `C¹` vector field.
* `along_xi_along_eq` (one integration by parts, pointwise form): for scalar fields `a`, `g`,
  `a ξ(Bg) = ∇ · Y₁ − (Ba)(ξg) + E · (∇a × ∇g) − ∇ · Y₂ − a d (Bg)` with
  `Y₁ = a (Bg) ξ`, `Y₂ = ψ ∇a × ∇g`. It uses `∇ · ξ = d`, the Lagrange identity and
  `∇ · (∇a × ∇g) = 0`, but not `∇ · B = 0`.
* `ball_estimate` (**Remark [ball]**): let `B` be `C^∞` on the ball `U = B_r(x₀)`, nonzero
  there, with `R(B) ≠ 0` on `U`. There is a constant `C` (depending on `B`, `x₀`, `r` only)
  such that for every `C¹` generator `ξ` with `|ξ(x₀)| = 1` that is `L`-Lipschitz on `U`, every
  `C¹` potential `ψ`, and every bound `δ` on `|d|`, `|E|`, `|h|` over `U`,
  `1 − L r ≤ C δ`.
* `VacuumField.ball_estimate`: the same for a vacuum field on a region containing the ball
  (vacuum fields are analytic, hence `C^∞`).

## Proof

Fix a bump `χ ≥ 0` with integral one supported in the closed ball `K = B̄_{r/2}(x₀) ⊆ U`, and
the vector fields `A₀, A₁, A₂` with `⟪v, A_i⟫ = α_i`, where `α = M^{-t}(χ v)`; explicitly
`A_i = (χ / R) (r_{i+1} × r_{i+2})`. Put `Bv = A₁ − DA₂ · B` and `F = A₀ − DBv · B`, so that
for `v = ξ(x₀)` the paper's `b = α₁ − Lα₂` and `f = α₀ − Lb` are `⟪v, Bv⟫` and `⟪v, F⟫`. Two
applications of `along_xi_along_eq`, integrated with `integral_fieldDiv_eq_zero`, give

`∫ χ v · ξ = ∫ {2|B| f h − d (b p + α₂ w) + E · (∇b × ∇q + ∇α₂ × ∇p)}`.

The left side is at least `1 − L r`. The integrand on the right is bounded by `δ` times
`2|B| |F| + |A₂| |w| + |Bv| |p| + ‖DA₂‖ |∇p| + ‖DBv‖ |∇q|`, which depends on `B`, `χ` but not
on `v`, `ξ` or `ψ`; it is continuous on `K`, hence bounded by some `M`, and
`C = M vol(K)` works. The coefficients here are linear in `v`, as in the paper; writing them as
`⟪v, ·⟫` against fixed vector fields makes the uniformity in `|v| = 1` explicit.

The hypothesis `L r < 1` of the paper is not needed: the inequality is vacuous otherwise.
-/

open scoped RealInnerProductSpace
open InnerProductSpace MeasureTheory Metric Topology Filter
open scoped ContDiff

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## Functions vanishing off a closed set -/

section Vanish

variable {F : Type*} [NormedAddCommGroup F] {K U : Set Space}

theorem tsupport_subset_of_vanish {f : Space → F} (hK : IsClosed K)
    (hf : ∀ y ∉ K, f y = 0) : tsupport f ⊆ K :=
  closure_minimal (fun y hy => by_contra fun h => hy (hf y h)) hK

theorem hasCompactSupport_of_vanish {f : Space → F} (hK : IsCompact K)
    (hf : ∀ y ∉ K, f y = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hK hf

variable [NormedSpace ℝ F]

theorem fderiv_vanish {f : Space → F} (hK : IsClosed K) (hf : ∀ y ∉ K, f y = 0) :
    ∀ y ∉ K, fderiv ℝ f y = 0 := by
  intro y hy
  have hev : f =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hy) fun z hz => hf z hz
  rw [hev.fderiv_eq]
  simp

theorem contDiff_of_vanish {f : Space → F} {n : WithTop ℕ∞} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ n f U) (hv : ∀ y ∉ K, f y = 0) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    have hev : f =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) fun z hz => hv z hz
    exact contDiffAt_const.congr_of_eventuallyEq hev

omit [NormedSpace ℝ F] in
theorem continuous_of_vanish {f : Space → F} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) (hf : ContinuousOn f U) (hv : ∀ y ∉ K, f y = 0) : Continuous f :=
  hf.continuous_of_tsupport_subset hU ((tsupport_subset_of_vanish hK hv).trans hKU)

end Vanish

/-! ## Integrals of derivatives and divergences -/

/-- `∫ Df(x) u dx = 0` for a compactly supported `C¹` function. -/
theorem integral_fderiv_eq_zero {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (u : Space) : ∫ x, fderiv ℝ f x u = 0 := by
  have hcont : Continuous fun x => fderiv ℝ f x u :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ f x u := hc.fderiv_apply (𝕜 := ℝ) u
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
    (g := fun _ => (1 : ℝ)) (v := u) ?_ ?_ ?_ (fun x _ => hf.differentiable one_ne_zero x)
    (fun x _ => differentiableAt_const _)
  · simpa using h.symm
  · simpa using hcont.integrable_of_hasCompactSupport hcs
  · simp
  · simpa using hf.continuous.integrable_of_hasCompactSupport hc

theorem fderiv_apply_coord {Y : Space → Space} {x : Space} (hY : DifferentiableAt ℝ Y x)
    (i : Fin 3) (u : Space) : fderiv ℝ Y x u i = fderiv ℝ (fun y => Y y i) x u := by
  have h : HasFDerivAt (fun y => Y y i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ Y x)) x :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x hY.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem continuous_fieldDiv {Y : Space → Space} (hY : ContDiff ℝ 1 Y) :
    Continuous (fieldDiv Y) := by
  have h := hY.continuous_fderiv one_ne_zero
  have : fieldDiv Y = fun x => ∑ i : Fin 3, fderiv ℝ Y x (coordVec i) i := rfl
  rw [this]
  fun_prop

/-- **Divergence theorem with compact support**: `∫ ∇ · Y = 0`. -/
theorem integral_fieldDiv_eq_zero {Y : Space → Space} (hY : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) : ∫ x, fieldDiv Y x = 0 := by
  have hcoord : ∀ x, fieldDiv Y x =
      ∑ i : Fin 3, fderiv ℝ (fun y => Y y i) x (coordVec i) := by
    intro x
    simp only [fieldDiv, divOp]
    exact Finset.sum_congr rfl fun i _ =>
      fderiv_apply_coord (hY.differentiable one_ne_zero x) i (coordVec i)
  simp_rw [hcoord]
  have hi : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => Y y i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hY
  have hci : ∀ i : Fin 3, HasCompactSupport (fun y => Y y i) := fun i =>
    hc.comp_left (g := fun v : Space => v i) rfl
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_fderiv_eq_zero (hi i) (hci i) _
  · intro i _
    exact ((hi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      |>.integrable_of_hasCompactSupport ((hci i).fderiv_apply (𝕜 := ℝ) _)

theorem integrable_fieldDiv {Y : Space → Space} {K : Set Space} (hY : ContDiff ℝ 1 Y)
    (hK : IsCompact K) (hv : ∀ y ∉ K, Y y = 0) : Integrable (fieldDiv Y) := by
  refine (continuous_fieldDiv hY).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish hK fun y hy => ?_)
  simp [fieldDiv, fderiv_vanish hK.isClosed hv y hy, divOp]

theorem fieldDiv_vanish {Y : Space → Space} {K : Set Space} (hK : IsClosed K)
    (hv : ∀ y ∉ K, Y y = 0) : ∀ y ∉ K, fieldDiv Y y = 0 := by
  intro y hy
  simp [fieldDiv, fderiv_vanish hK hv y hy, divOp]

/-! ## Pointwise identities -/

/-- A linear functional in Cartesian coordinates. -/
theorem dual_apply_coords (φ : Space →L[ℝ] ℝ) (v : Space) :
    φ v = v 0 * φ (coordVec 0) + v 1 * φ (coordVec 1) + v 2 * φ (coordVec 2) := by
  have hv : v = v 0 • coordVec 0 + v 1 • coordVec 1 + v 2 • coordVec 2 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp

/-- **Product rule for the divergence**: `∇ · (Φ V) = V Φ + Φ ∇ · V`. -/
theorem fieldDiv_smul {Φ : Space → ℝ} {V : Space → Space} {x : Space}
    (hΦ : DifferentiableAt ℝ Φ x) (hV : DifferentiableAt ℝ V x) :
    fieldDiv (fun y => Φ y • V y) x = along V Φ x + Φ x * fieldDiv V x := by
  have h : HasFDerivAt (fun y => Φ y • V y) _ x := hΦ.hasFDerivAt.smul hV.hasFDerivAt
  rw [fieldDiv, h.fderiv, divOp_apply, fieldDiv, divOp_apply, along,
    dual_apply_coords (fderiv ℝ Φ x) (V x)]
  simp
  ring

/-- A self-adjoint operator has a symmetric matrix. -/
theorem selfAdjoint_coord {H : Space →L[ℝ] Space} (hH : IsSelfAdjoint H) (i j : Fin 3) :
    H (coordVec j) i = H (coordVec i) j := by
  have h := hH.isSymmetric (coordVec i) (coordVec j)
  simp only [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] at h
  simpa using h.symm

/-- `∇ · (∇a × ∇g) = 0` for `C²` functions `a`, `g`. -/
theorem fieldDiv_cross_gradient {a g : Space → ℝ} {x : Space} (ha : ContDiffAt ℝ 2 a x)
    (hg : ContDiffAt ℝ 2 g x) :
    fieldDiv (fun y => cross (gradient a y) (gradient g y)) x = 0 := by
  have hA := (hasFDerivAt_gradient ha).differentiableAt.hasFDerivAt
  have hG := (hasFDerivAt_gradient hg).differentiableAt.hasFDerivAt
  have h := crossBilinear.hasFDerivAt_of_bilinear hA hG
  have hsa := selfAdjoint_coord (isSelfAdjoint_fderiv_gradient ha)
  have hsg := selfAdjoint_coord (isSelfAdjoint_fderiv_gradient hg)
  change fieldDiv (fun y => crossBilinear (gradient a y) (gradient g y)) x = 0
  rw [fieldDiv, h.fderiv, divOp_apply]
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, crossBilinear_apply, PiLp.add_apply]
  simp only [cross, crossProduct, LinearMap.mk₂_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hsa 0 1, hsa 0 2, hsa 1 2, hsg 0 1, hsg 0 2, hsg 1 2]
  ring

/-- **Lagrange identity** `(b × ξ) · (u × w) = (b · u)(ξ · w) − (b · w)(ξ · u)`. -/
theorem inner_cross_cross_lagrange (b ξ u w : Space) :
    ⟪cross b ξ, cross u w⟫ = ⟪b, u⟫ * ⟪ξ, w⟫ - ⟪b, w⟫ * ⟪ξ, u⟫ := by
  simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cross_zero_left'' (u : Space) : cross 0 u = 0 := by
  ext i
  fin_cases i <;> simp [cross, crossProduct]

/-- The error `E = B × ξ + ∇ψ` of the potential equation. -/
def errE (B ξ : Space → Space) (ψ : Space → ℝ) (x : Space) : Space :=
  cross (B x) (ξ x) + gradient ψ x

/-- The flux field `Y₁ = a (Bg) ξ` of the first integration by parts. -/
def flowY (a g : Space → ℝ) (B ξ : Space → Space) (y : Space) : Space :=
  (a y * along B g y) • ξ y

/-- The flux field `Y₂ = ψ ∇a × ∇g` of the second integration by parts. -/
def potY (a g ψ : Space → ℝ) (y : Space) : Space :=
  ψ y • cross (gradient a y) (gradient g y)

/-- **One integration by parts, pointwise.** For `C²` functions `a`, `g`:
`a ξ(Bg) = ∇ · Y₁ − (Ba)(ξg) + E · (∇a × ∇g) − ∇ · Y₂ − a (∇ · ξ) (Bg)`. -/
theorem along_xi_along_eq {a g ψ : Space → ℝ} {B ξ : Space → Space} {x : Space}
    (ha : ContDiffAt ℝ 2 a x) (hg : ContDiffAt ℝ 2 g x)
    (hBg : DifferentiableAt ℝ (along B g) x) (hξ : DifferentiableAt ℝ ξ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    a x * along ξ (along B g) x =
      fieldDiv (flowY a g B ξ) x - along B a x * along ξ g x
        + ⟪errE B ξ ψ x, cross (gradient a x) (gradient g x)⟫
        - fieldDiv (potY a g ψ) x - a x * fieldDiv ξ x * along B g x := by
  have hda : DifferentiableAt ℝ a x := ha.differentiableAt (by norm_num)
  have h1 : fieldDiv (flowY a g B ξ) x =
      along ξ (fun y => a y * along B g y) x + a x * along B g x * fieldDiv ξ x :=
    fieldDiv_smul (hda.mul hBg) hξ
  have h1' : along ξ (fun y => a y * along B g y) x =
      a x * along ξ (along B g) x + along B g x * along ξ a x := by
    rw [along, fderiv_fun_mul hda hBg]
    simp only [add_apply, smul_apply, smul_eq_mul, along]
  have hcd : DifferentiableAt ℝ (fun y => cross (gradient a y) (gradient g y)) x :=
    (crossBilinear.hasFDerivAt_of_bilinear
      (hasFDerivAt_gradient ha).differentiableAt.hasFDerivAt
      (hasFDerivAt_gradient hg).differentiableAt.hasFDerivAt).differentiableAt
  have h2 : fieldDiv (potY a g ψ) x =
      along (fun y => cross (gradient a y) (gradient g y)) ψ x + ψ x * 0 := by
    rw [← fieldDiv_cross_gradient ha hg]
    exact fieldDiv_smul hψ hcd
  have hL := inner_cross_cross_lagrange (B x) (ξ x) (gradient a x) (gradient g x)
  rw [along_eq_inner] at h2
  rw [errE, inner_add_left, hL, h1, h1', h2, along_eq_inner B a, along_eq_inner ξ g,
    along_eq_inner ξ a, along_eq_inner B g, real_inner_comm (gradient ψ x)]
  ring

/-- **Reciprocal basis**: `R ⟪v, u⟫ = Σᵢ ⟪v, r_{i+1} × r_{i+2}⟫ ⟪u, rᵢ⟫` with
`R = ⟪r₀, r₁ × r₂⟫`, i.e. `M^t M^{-t} = 1` written with the adjugate. -/
theorem tripleDet_mul_inner (r0 r1 r2 v u : Space) :
    tripleDet r0 r1 r2 * ⟪v, u⟫ = ⟪v, cross r1 r2⟫ * ⟪u, r0⟫ + ⟪v, cross r2 r0⟫ * ⟪u, r1⟫ +
      ⟪v, cross r0 r1⟫ * ⟪u, r2⟫ := by
  simp [tripleDet, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- `ξ q = 2 |B| (ξ · ∇|B|)` where `B ≠ 0`. -/
theorem along_qB_eq {B ξ : Space → Space} {y : Space} (hB : DifferentiableAt ℝ B y)
    (hB0 : B y ≠ 0) :
    along ξ (qB B) y = 2 * ‖B y‖ * fderiv ℝ (fun z => ‖B z‖) y (ξ y) := by
  have hn : DifferentiableAt ℝ (fun z => ‖B z‖) y := hB.norm ℝ hB0
  change fderiv ℝ (fun z => ‖B z‖ ^ 2) y (ξ y) = _
  rw [(hn.hasFDerivAt.pow 2).fderiv]
  simp

theorem hasFDerivAt_inner_const {A : Space → Space} {y : Space} (hA : DifferentiableAt ℝ A y)
    (v : Space) :
    HasFDerivAt (fun z => ⟪v, A z⟫) ((innerSL ℝ v).comp (fderiv ℝ A y)) y :=
  (innerSL ℝ v).hasFDerivAt.comp y hA.hasFDerivAt

theorem along_inner_const {A V : Space → Space} {y : Space} (hA : DifferentiableAt ℝ A y)
    (v : Space) : along V (fun z => ⟪v, A z⟫) y = ⟪v, fderiv ℝ A y (V y)⟫ := by
  rw [along, (hasFDerivAt_inner_const hA v).fderiv]
  simp

theorem norm_gradient_inner_const_le {A : Space → Space} {y : Space}
    (hA : DifferentiableAt ℝ A y) (v : Space) :
    ‖gradient (fun z => ⟪v, A z⟫) y‖ ≤ ‖v‖ * ‖fderiv ℝ A y‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map, (hasFDerivAt_inner_const hA v).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]

/-! ## Smoothness -/

section Smooth

variable {U : Set Space}

theorem contDiffOn_along_infty {V : Space → Space} {f : Space → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hV : ContDiffOn ℝ ∞ V U) : ContDiffOn ℝ ∞ (along V f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply hV

theorem contDiffOn_gradient_infty {f : Space → ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (gradient f) U := by
  rw [gradient_eq_dualToSpace]
  exact dualToSpace.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))

theorem contDiff_gradient_infty {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) := by
  rw [gradient_eq_dualToSpace]
  exact dualToSpace.contDiff.comp (hf.fderiv_right (by simp))

theorem contDiffOn_cross {n : WithTop ℕ∞} {f g : Space → Space} (hf : ContDiffOn ℝ n f U)
    (hg : ContDiffOn ℝ n g U) : ContDiffOn ℝ n (fun y => cross (f y) (g y)) U :=
  (crossBilinear.contDiff.comp_contDiffOn hf).clm_apply hg

theorem contDiffOn_qB_infty {B : Space → Space} (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (qB B) U := by
  have : (qB B) = fun x => ⟪B x, B x⟫ := by
    funext x; simp [qB]
  rw [this]
  exact hB.inner ℝ hB

end Smooth

/-! ## The coefficient fields -/

/-- `χ / R(B)`. -/
def coefScale (B : Space → Space) (χ : Space → ℝ) (y : Space) : ℝ := χ y * (rankForm B y)⁻¹

/-- `A₀ = (χ / R) ∇p × ∇w`, so that `⟪v, A₀⟫ = α₀` for `α = M^{-t}(χ v)`. -/
def coefA0 (B : Space → Space) (χ : Space → ℝ) (y : Space) : Space :=
  coefScale B χ y • cross (gradient (pB B) y) (gradient (wB B) y)

/-- `A₁ = (χ / R) ∇w × ∇q`. -/
def coefA1 (B : Space → Space) (χ : Space → ℝ) (y : Space) : Space :=
  coefScale B χ y • cross (gradient (wB B) y) (gradient (qB B) y)

/-- `A₂ = (χ / R) ∇q × ∇p`. -/
def coefA2 (B : Space → Space) (χ : Space → ℝ) (y : Space) : Space :=
  coefScale B χ y • cross (gradient (qB B) y) (gradient (pB B) y)

/-- `Bv = A₁ − DA₂ · B`, so that `⟪v, Bv⟫ = b = α₁ − Lα₂`. -/
def coefBv (B : Space → Space) (χ : Space → ℝ) (y : Space) : Space :=
  coefA1 B χ y - fderiv ℝ (coefA2 B χ) y (B y)

/-- `F = A₀ − DBv · B`, so that `⟪v, F⟫ = f = α₀ − Lb`. -/
def coefF (B : Space → Space) (χ : Space → ℝ) (y : Space) : Space :=
  coefA0 B χ y - fderiv ℝ (coefBv B χ) y (B y)

/-- The weight bounding the integrand of the identity, uniformly in `|v| = 1`. -/
def ballWeight (B : Space → Space) (χ : Space → ℝ) (y : Space) : ℝ :=
  2 * ‖B y‖ * ‖coefF B χ y‖ + (‖coefA2 B χ y‖ * |wB B y| + ‖coefBv B χ y‖ * |pB B y|) +
    (‖fderiv ℝ (coefA2 B χ) y‖ * ‖gradient (pB B) y‖ +
      ‖fderiv ℝ (coefBv B χ) y‖ * ‖gradient (qB B) y‖)

/-- The sum of the four divergences produced by the two integrations by parts. -/
def ballDiv (B : Space → Space) (χ : Space → ℝ) (ξ : Space → Space) (ψ : Space → ℝ)
    (v y : Space) : ℝ :=
  fieldDiv (flowY (fun z => ⟪v, coefA2 B χ z⟫) (pB B) B ξ) y -
    fieldDiv (potY (fun z => ⟪v, coefA2 B χ z⟫) (pB B) ψ) y +
    fieldDiv (flowY (fun z => ⟪v, coefBv B χ z⟫) (qB B) B ξ) y -
    fieldDiv (potY (fun z => ⟪v, coefBv B χ z⟫) (qB B) ψ) y

/-- Hypotheses on the field and the cut-off: `B` is `C^∞` on the open set `U` with `R(B) ≠ 0`,
and `χ` is `C^∞` and vanishes off the compact set `K ⊆ U`. -/
structure BallData (B : Space → Space) (χ : Space → ℝ) (U K : Set Space) : Prop where
  isOpen : IsOpen U
  isCompact : IsCompact K
  subset : K ⊆ U
  contDiffOn : ContDiffOn ℝ ∞ B U
  rank_ne : ∀ y ∈ U, rankForm B y ≠ 0
  bump : ContDiff ℝ ∞ χ
  bump_vanish : ∀ y ∉ K, χ y = 0

namespace BallData

variable {B : Space → Space} {χ : Space → ℝ} {U K : Set Space} (D : BallData B χ U K)
include D

theorem qB_smooth : ContDiffOn ℝ ∞ (qB B) U := contDiffOn_qB_infty D.contDiffOn

theorem pB_smooth : ContDiffOn ℝ ∞ (pB B) U :=
  contDiffOn_along_infty D.isOpen D.qB_smooth D.contDiffOn

theorem wB_smooth : ContDiffOn ℝ ∞ (wB B) U :=
  contDiffOn_along_infty D.isOpen D.pB_smooth D.contDiffOn

theorem rankForm_smooth : ContDiffOn ℝ ∞ (rankForm B) U :=
  (contDiffOn_gradient_infty D.isOpen D.qB_smooth).inner ℝ
    (contDiffOn_cross (contDiffOn_gradient_infty D.isOpen D.pB_smooth)
      (contDiffOn_gradient_infty D.isOpen D.wB_smooth))

theorem scale_smooth : ContDiffOn ℝ ∞ (coefScale B χ) U :=
  D.bump.contDiffOn.mul (D.rankForm_smooth.inv D.rank_ne)

theorem scale_vanish : ∀ y ∉ K, coefScale B χ y = 0 := fun y hy => by
  simp [coefScale, D.bump_vanish y hy]

theorem A0_smooth : ContDiff ℝ ∞ (coefA0 B χ) :=
  contDiff_of_vanish D.isOpen D.isCompact.isClosed D.subset
    (D.scale_smooth.smul (contDiffOn_cross (contDiffOn_gradient_infty D.isOpen D.pB_smooth)
      (contDiffOn_gradient_infty D.isOpen D.wB_smooth)))
    fun y hy => by simp [coefA0, D.scale_vanish y hy]

theorem A1_smooth : ContDiff ℝ ∞ (coefA1 B χ) :=
  contDiff_of_vanish D.isOpen D.isCompact.isClosed D.subset
    (D.scale_smooth.smul (contDiffOn_cross (contDiffOn_gradient_infty D.isOpen D.wB_smooth)
      (contDiffOn_gradient_infty D.isOpen D.qB_smooth)))
    fun y hy => by simp [coefA1, D.scale_vanish y hy]

theorem A2_vanish : ∀ y ∉ K, coefA2 B χ y = 0 := fun y hy => by
  simp [coefA2, D.scale_vanish y hy]

theorem A2_smooth : ContDiff ℝ ∞ (coefA2 B χ) :=
  contDiff_of_vanish D.isOpen D.isCompact.isClosed D.subset
    (D.scale_smooth.smul (contDiffOn_cross (contDiffOn_gradient_infty D.isOpen D.qB_smooth)
      (contDiffOn_gradient_infty D.isOpen D.pB_smooth)))
    D.A2_vanish

theorem Bv_vanish : ∀ y ∉ K, coefBv B χ y = 0 := fun y hy => by
  simp [coefBv, coefA1, D.scale_vanish y hy,
    fderiv_vanish D.isCompact.isClosed D.A2_vanish y hy]

theorem Bv_smooth : ContDiff ℝ ∞ (coefBv B χ) :=
  contDiff_of_vanish D.isOpen D.isCompact.isClosed D.subset
    (D.A1_smooth.contDiffOn.sub
      ((D.A2_smooth.fderiv_right (by simp)).contDiffOn.clm_apply D.contDiffOn))
    D.Bv_vanish

theorem F_vanish : ∀ y ∉ K, coefF B χ y = 0 := fun y hy => by
  simp [coefF, coefA0, D.scale_vanish y hy,
    fderiv_vanish D.isCompact.isClosed D.Bv_vanish y hy]

theorem F_continuousOn : ContinuousOn (coefF B χ) U :=
  D.A0_smooth.continuous.continuousOn.sub
    ((D.Bv_smooth.continuous_fderiv (by simp)).continuousOn.clm_apply
      D.contDiffOn.continuousOn)

theorem weight_continuousOn : ContinuousOn (ballWeight B χ) U := by
  have hB := D.contDiffOn.continuousOn
  have hF := D.F_continuousOn
  have hA2 := D.A2_smooth.continuous.continuousOn (s := U)
  have hBv := D.Bv_smooth.continuous.continuousOn (s := U)
  have hdA2 := (D.A2_smooth.continuous_fderiv (by simp)).continuousOn (s := U)
  have hdBv := (D.Bv_smooth.continuous_fderiv (by simp)).continuousOn (s := U)
  have hw := D.wB_smooth.continuousOn
  have hp := D.pB_smooth.continuousOn
  have hgp := (contDiffOn_gradient_infty D.isOpen D.pB_smooth).continuousOn
  have hgq := (contDiffOn_gradient_infty D.isOpen D.qB_smooth).continuousOn
  unfold ballWeight
  fun_prop


/-- **The identity of Remark [ball], pointwise.** At a point `y ∈ U`, with `a₂ = ⟪v, A₂⟫`,
`b = ⟪v, Bv⟫`, `f = ⟪v, F⟫`:
`χ v · ξ − (four divergences) = f (ξ q) + E · (∇a₂ × ∇p + ∇b × ∇q) − d (a₂ w + b p)`. -/
theorem identity {ξ : Space → Space} {ψ : Space → ℝ} (v : Space) {y : Space} (hy : y ∈ U)
    (hξ : DifferentiableAt ℝ ξ y) (hψ : DifferentiableAt ℝ ψ y) :
    χ y * ⟪v, ξ y⟫ - ballDiv B χ ξ ψ v y =
      ⟪v, coefF B χ y⟫ * along ξ (qB B) y +
        ⟪errE B ξ ψ y,
          cross (gradient (fun z => ⟪v, coefA2 B χ z⟫) y) (gradient (pB B) y) +
            cross (gradient (fun z => ⟪v, coefBv B χ z⟫) y) (gradient (qB B) y)⟫ -
        fieldDiv ξ y * (⟪v, coefA2 B χ y⟫ * wB B y + ⟪v, coefBv B χ y⟫ * pB B y) := by
  have hUy := D.isOpen.mem_nhds hy
  have hq2 : ContDiffAt ℝ 2 (qB B) y := (D.qB_smooth.contDiffAt hUy).of_le (by simp)
  have hp2 : ContDiffAt ℝ 2 (pB B) y := (D.pB_smooth.contDiffAt hUy).of_le (by simp)
  have hpd : DifferentiableAt ℝ (along B (qB B)) y :=
    (D.pB_smooth.contDiffAt hUy).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ (along B (pB B)) y :=
    (D.wB_smooth.contDiffAt hUy).differentiableAt (by simp)
  have ha2 : ContDiffAt ℝ 2 (fun z => ⟪v, coefA2 B χ z⟫) y :=
    ((contDiff_const.inner ℝ D.A2_smooth).of_le (by simp)).contDiffAt
  have hb : ContDiffAt ℝ 2 (fun z => ⟪v, coefBv B χ z⟫) y :=
    ((contDiff_const.inner ℝ D.Bv_smooth).of_le (by simp)).contDiffAt
  have P2 := along_xi_along_eq (ψ := ψ) (ξ := ξ) ha2 hp2 hwd hξ hψ
  have Pb := along_xi_along_eq (ψ := ψ) (ξ := ξ) hb hq2 hpd hξ hψ
  have e1 : ⟪v, coefA1 B χ y⟫ =
      ⟪v, coefBv B χ y⟫ + along B (fun z => ⟪v, coefA2 B χ z⟫) y := by
    rw [along_inner_const (D.A2_smooth.differentiable (by simp) y), coefBv, inner_sub_right]
    ring
  have e0 : ⟪v, coefA0 B χ y⟫ =
      ⟪v, coefF B χ y⟫ + along B (fun z => ⟪v, coefBv B χ z⟫) y := by
    rw [along_inner_const (D.Bv_smooth.differentiable (by simp) y), coefF, inner_sub_right]
    ring
  have hR := D.rank_ne y hy
  have ht : rankForm B y * ⟪v, ξ y⟫ =
      ⟪v, cross (gradient (pB B) y) (gradient (wB B) y)⟫ * ⟪ξ y, gradient (qB B) y⟫ +
        ⟪v, cross (gradient (wB B) y) (gradient (qB B) y)⟫ * ⟪ξ y, gradient (pB B) y⟫ +
        ⟪v, cross (gradient (qB B) y) (gradient (pB B) y)⟫ * ⟪ξ y, gradient (wB B) y⟫ :=
    tripleDet_mul_inner _ _ _ v (ξ y)
  have hRR : (rankForm B y)⁻¹ * rankForm B y = 1 := inv_mul_cancel₀ hR
  have e3 : χ y * ⟪v, ξ y⟫ = ⟪v, coefA0 B χ y⟫ * along ξ (qB B) y +
      ⟪v, coefA1 B χ y⟫ * along ξ (pB B) y + ⟪v, coefA2 B χ y⟫ * along ξ (wB B) y := by
    rw [along_eq_inner, along_eq_inner, along_eq_inner]
    simp only [coefA0, coefA1, coefA2, coefScale, inner_smul_right]
    linear_combination (χ y * (rankForm B y)⁻¹) * ht - χ y * ⟪v, ξ y⟫ * hRR
  have hw : wB B = along B (pB B) := rfl
  have hp : pB B = along B (qB B) := rfl
  simp only [hw, hp] at P2 Pb e3 ⊢
  simp only [ballDiv, hp, inner_add_right]
  linear_combination e3 + along ξ (qB B) y * e0 + along ξ (along B (qB B)) y * e1 + P2 + Pb

/-- **Pointwise bound** on the integrand of the identity, uniform in `|v| = 1`. -/
theorem rhs_bound {ξ : Space → Space} {ψ : Space → ℝ} {v : Space} (hv : ‖v‖ = 1) {δ : ℝ}
    {y : Space} (hy : y ∈ U) (hB0 : B y ≠ 0) (hd : |fieldDiv ξ y| ≤ δ)
    (hE : ‖errE B ξ ψ y‖ ≤ δ) (hh : |fderiv ℝ (fun z => ‖B z‖) y (ξ y)| ≤ δ) :
    |⟪v, coefF B χ y⟫ * along ξ (qB B) y +
        ⟪errE B ξ ψ y,
          cross (gradient (fun z => ⟪v, coefA2 B χ z⟫) y) (gradient (pB B) y) +
            cross (gradient (fun z => ⟪v, coefBv B χ z⟫) y) (gradient (qB B) y)⟫ -
        fieldDiv ξ y * (⟪v, coefA2 B χ y⟫ * wB B y + ⟪v, coefBv B χ y⟫ * pB B y)| ≤
      δ * ballWeight B χ y := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hd
  have hBd : DifferentiableAt ℝ B y :=
    (D.contDiffOn.contDiffAt (D.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hin (w : Space) : |⟪v, w⟫| ≤ ‖w‖ := by
    simpa [hv] using abs_real_inner_le_norm v w
  have t1 : |⟪v, coefF B χ y⟫ * along ξ (qB B) y| ≤ δ * (2 * ‖B y‖ * ‖coefF B χ y‖) := by
    have hT : |along ξ (qB B) y| ≤ 2 * ‖B y‖ * δ := by
      rw [along_qB_eq hBd hB0, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    calc |⟪v, coefF B χ y⟫ * along ξ (qB B) y|
        = |⟪v, coefF B χ y⟫| * |along ξ (qB B) y| := abs_mul _ _
      _ ≤ ‖coefF B χ y‖ * (2 * ‖B y‖ * δ) :=
          mul_le_mul (hin _) hT (abs_nonneg _) (norm_nonneg _)
      _ = δ * (2 * ‖B y‖ * ‖coefF B χ y‖) := by ring
  have hgA := norm_gradient_inner_const_le (D.A2_smooth.differentiable (by simp) y) v
  have hgB := norm_gradient_inner_const_le (D.Bv_smooth.differentiable (by simp) y) v
  rw [hv, one_mul] at hgA hgB
  have t2 : |⟪errE B ξ ψ y,
          cross (gradient (fun z => ⟪v, coefA2 B χ z⟫) y) (gradient (pB B) y) +
            cross (gradient (fun z => ⟪v, coefBv B χ z⟫) y) (gradient (qB B) y)⟫| ≤
      δ * (‖fderiv ℝ (coefA2 B χ) y‖ * ‖gradient (pB B) y‖ +
        ‖fderiv ℝ (coefBv B χ) y‖ * ‖gradient (qB B) y‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul hE ?_ (norm_nonneg _) hδ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right hgA (norm_nonneg _))
    · exact (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right hgB (norm_nonneg _))
  have t3 : |fieldDiv ξ y * (⟪v, coefA2 B χ y⟫ * wB B y + ⟪v, coefBv B χ y⟫ * pB B y)| ≤
      δ * (‖coefA2 B χ y‖ * |wB B y| + ‖coefBv B χ y‖ * |pB B y|) := by
    rw [abs_mul]
    refine mul_le_mul hd ?_ (abs_nonneg _) hδ
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul_of_nonneg_right (hin _) (abs_nonneg _)
  calc _ ≤ |⟪v, coefF B χ y⟫ * along ξ (qB B) y| + |⟪errE B ξ ψ y,
          cross (gradient (fun z => ⟪v, coefA2 B χ z⟫) y) (gradient (pB B) y) +
            cross (gradient (fun z => ⟪v, coefBv B χ z⟫) y) (gradient (qB B) y)⟫| +
        |fieldDiv ξ y * (⟪v, coefA2 B χ y⟫ * wB B y + ⟪v, coefBv B χ y⟫ * pB B y)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = δ * ballWeight B χ y := by unfold ballWeight; ring

/-- The four divergence terms are integrable, integrate to zero and vanish off `K`. -/
theorem ballDiv_props {ξ : Space → Space} {ψ : Space → ℝ} (v : Space)
    (hξ : ContDiffOn ℝ 1 ξ U) (hψ : ContDiffOn ℝ 1 ψ U) :
    Integrable (ballDiv B χ ξ ψ v) ∧ ∫ y, ballDiv B χ ξ ψ v y = 0 ∧
      ∀ y ∉ K, ballDiv B χ ξ ψ v y = 0 := by
  have hKc := D.isCompact.isClosed
  have flow : ∀ {a g : Space → ℝ}, ContDiff ℝ ∞ a → (∀ y ∉ K, a y = 0) →
      ContDiffOn ℝ ∞ (along B g) U →
      ContDiff ℝ 1 (flowY a g B ξ) ∧ ∀ y ∉ K, flowY a g B ξ y = 0 := by
    intro a g ha hav hg
    refine ⟨contDiff_of_vanish D.isOpen hKc D.subset
      (((ha.contDiffOn.of_le (by simp)).mul (hg.of_le (by simp))).smul hξ) ?_, ?_⟩ <;>
      intro y hy <;> simp [flowY, hav y hy]
  have pot : ∀ {a g : Space → ℝ}, ContDiff ℝ ∞ a → (∀ y ∉ K, a y = 0) →
      ContDiffOn ℝ ∞ g U →
      ContDiff ℝ 1 (potY a g ψ) ∧ ∀ y ∉ K, potY a g ψ y = 0 := by
    intro a g ha hav hg
    have hga : ∀ y ∉ K, gradient a y = 0 := fun y hy => by
      simp [gradient, fderiv_vanish hKc hav y hy]
    refine ⟨contDiff_of_vanish D.isOpen hKc D.subset
      (hψ.smul (contDiffOn_cross ((contDiff_gradient_infty ha).contDiffOn.of_le (by simp))
        ((contDiffOn_gradient_infty D.isOpen hg).of_le (by simp)))) ?_, ?_⟩ <;>
      intro y hy <;> simp [potY, hga y hy, cross_zero_left'']
  have ha2 : ContDiff ℝ ∞ (fun z => ⟪v, coefA2 B χ z⟫) := contDiff_const.inner ℝ D.A2_smooth
  have ha2v : ∀ y ∉ K, ⟪v, coefA2 B χ y⟫ = 0 := fun y hy => by simp [D.A2_vanish y hy]
  have hb : ContDiff ℝ ∞ (fun z => ⟪v, coefBv B χ z⟫) := contDiff_const.inner ℝ D.Bv_smooth
  have hbv : ∀ y ∉ K, ⟪v, coefBv B χ y⟫ = 0 := fun y hy => by simp [D.Bv_vanish y hy]
  obtain ⟨c1, v1⟩ := flow (g := pB B) ha2 ha2v D.wB_smooth
  obtain ⟨c2, v2⟩ := pot (g := pB B) ha2 ha2v D.pB_smooth
  obtain ⟨c3, v3⟩ := flow (g := qB B) hb hbv D.pB_smooth
  obtain ⟨c4, v4⟩ := pot (g := qB B) hb hbv D.qB_smooth
  have i1 := integrable_fieldDiv c1 D.isCompact v1
  have i2 := integrable_fieldDiv c2 D.isCompact v2
  have i3 := integrable_fieldDiv c3 D.isCompact v3
  have i4 := integrable_fieldDiv c4 D.isCompact v4
  refine ⟨((i1.sub i2).add i3).sub i4, ?_, fun y hy => ?_⟩
  · change ∫ y, ((fieldDiv (flowY (fun z => ⟪v, coefA2 B χ z⟫) (pB B) B ξ) -
      fieldDiv (potY (fun z => ⟪v, coefA2 B χ z⟫) (pB B) ψ) +
      fieldDiv (flowY (fun z => ⟪v, coefBv B χ z⟫) (qB B) B ξ)) -
      fieldDiv (potY (fun z => ⟪v, coefBv B χ z⟫) (qB B) ψ)) y = 0
    rw [integral_sub' ((i1.sub i2).add i3) i4, integral_add' (i1.sub i2) i3, integral_sub' i1 i2,
      integral_fieldDiv_eq_zero c1 (hasCompactSupport_of_vanish D.isCompact v1),
      integral_fieldDiv_eq_zero c2 (hasCompactSupport_of_vanish D.isCompact v2),
      integral_fieldDiv_eq_zero c3 (hasCompactSupport_of_vanish D.isCompact v3),
      integral_fieldDiv_eq_zero c4 (hasCompactSupport_of_vanish D.isCompact v4)]
    norm_num
  · simp [ballDiv, fieldDiv_vanish hKc v1 y hy, fieldDiv_vanish hKc v2 y hy,
      fieldDiv_vanish hKc v3 y hy, fieldDiv_vanish hKc v4 y hy]

end BallData

/-! ## Remark [ball] -/

/-- **Remark [ball]** (approximate weak quasisymmetry on a fixed ball). Let `B` be `C^∞` on
`U = B_r(x₀)`, nonzero there, with `R(B) = det M ≠ 0` on `U`. There is a constant `C`, depending
on `B`, `x₀` and `r` only, such that: for every generator `ξ` of class `C¹` on `U` with
`|ξ(x₀)| = 1` and Lipschitz constant `L` on `U`, every potential `ψ` of class `C¹` on `U`, and
every `δ` bounding the three errors `|∇ · ξ|`, `|B × ξ + ∇ψ|`, `|ξ · ∇|B||` on `U`,
`1 − L r ≤ C δ`. -/
theorem ball_estimate {B : Space → Space} {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hB : ContDiffOn ℝ ∞ B (ball x₀ r)) (hB0 : ∀ x ∈ ball x₀ r, B x ≠ 0)
    (hR : ∀ x ∈ ball x₀ r, rankForm B x ≠ 0) :
    ∃ C : ℝ, ∀ (ξ : Space → Space) (ψ : Space → ℝ) (L : NNReal) (δ : ℝ),
      ContDiffOn ℝ 1 ξ (ball x₀ r) → ContDiffOn ℝ 1 ψ (ball x₀ r) → ‖ξ x₀‖ = 1 →
      LipschitzOnWith L ξ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, |fieldDiv ξ x| ≤ δ) →
      (∀ x ∈ ball x₀ r, ‖errE B ξ ψ x‖ ≤ δ) →
      (∀ x ∈ ball x₀ r, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) →
      1 - L * r ≤ C * δ := by
  set U := ball x₀ r
  set K := closedBall x₀ (r / 2)
  let φ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set χ := φ.normed volume
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hχK : ∀ y ∉ K, χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (by rw [φ.tsupport_normed_eq]; exact hy)
  have D : BallData B χ U K :=
    ⟨isOpen_ball, isCompact_closedBall x₀ _, hKU, hB, hR, φ.contDiff_normed, hχK⟩
  obtain ⟨M, hM⟩ := D.isCompact.exists_bound_of_continuousOn (D.weight_continuousOn.mono hKU)
  refine ⟨M * volume.real K, ?_⟩
  intro ξ ψ L δ hξ hψ hξ0 hL hd hE hh
  set v := ξ x₀
  have hx₀ : x₀ ∈ U := mem_ball_self hr
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hd x₀ hx₀)
  have hξd : ∀ y ∈ U, DifferentiableAt ℝ ξ y := fun y hy =>
    (hξ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  have hψd : ∀ y ∈ U, DifferentiableAt ℝ ψ y := fun y hy =>
    (hψ.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero
  obtain ⟨hDi, hD0, hDv⟩ := D.ballDiv_props v hξ hψ
  -- the left side
  have hint1 : Integrable (fun y => χ y * ⟪v, ξ y⟫) := by
    have hv : ∀ y ∉ K, χ y * ⟪v, ξ y⟫ = 0 := fun y hy => by simp [hχK y hy]
    exact (continuous_of_vanish isOpen_ball D.isCompact.isClosed hKU
      (D.bump.continuous.continuousOn.mul (continuousOn_const.inner hξ.continuousOn)) hv
      ).integrable_of_hasCompactSupport (hasCompactSupport_of_vanish D.isCompact hv)
  have hlow : ∀ y ∈ K, 1 - L * r ≤ ⟪v, ξ y⟫ := by
    intro y hy
    have hdist : dist (ξ y) v ≤ L * dist y x₀ := hL.dist_le_mul y (hKU hy) x₀ hx₀
    have hyr : dist y x₀ ≤ r := (mem_closedBall.mp hy).trans (by linarith)
    have h1 : ⟪v, ξ y⟫ = ⟪v, v⟫ + ⟪v, ξ y - v⟫ := by rw [inner_sub_right]; ring
    have h2 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ0]; norm_num
    have h3 := (abs_le.mp (abs_real_inner_le_norm v (ξ y - v))).1
    rw [hξ0, one_mul, ← dist_eq_norm] at h3
    have h4 : (L : ℝ) * dist y x₀ ≤ L * r := mul_le_mul_of_nonneg_left hyr L.val_nonneg
    linarith
  have hχint : ∫ y, χ y * (1 - L * r) = 1 - L * r := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  have hge : 1 - L * r ≤ ∫ y, χ y * ⟪v, ξ y⟫ := by
    rw [← hχint]
    refine integral_mono (φ.integrable_normed.mul_const _) hint1 fun y => ?_
    by_cases hy : y ∈ K
    · exact mul_le_mul_of_nonneg_left (hlow y hy) (φ.nonneg_normed y)
    · simp [hχK y hy]
  -- the right side
  have hpt : ∀ y, ‖χ y * ⟪v, ξ y⟫ - ballDiv B χ ξ ψ v y‖ ≤ K.indicator (fun _ => δ * M) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs,
        D.identity v (hKU hy) (hξd y (hKU hy)) (hψd y (hKU hy))]
      refine (D.rhs_bound hξ0 (hKU hy) (hB0 y (hKU hy)) (hd y (hKU hy)) (hE y (hKU hy))
        (hh y (hKU hy))).trans (mul_le_mul_of_nonneg_left ?_ hδ)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y hy)
    · simp [Set.indicator_of_notMem hy, hχK y hy, hDv y hy]
  have hind : Integrable (K.indicator fun _ => δ * M) :=
    (integrableOn_const D.isCompact.measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hbound := norm_integral_le_of_norm_le hind (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at hbound
  rw [integral_sub hint1 hDi, hD0, sub_zero, Real.norm_eq_abs] at hbound
  calc 1 - L * r ≤ ∫ y, χ y * ⟪v, ξ y⟫ := hge
    _ ≤ |∫ y, χ y * ⟪v, ξ y⟫| := le_abs_self _
    _ ≤ volume.real K * (δ * M) := hbound
    _ = M * volume.real K * δ := by ring

/-- **Remark [ball] for vacuum fields.** A vacuum field on `Ω` is analytic, hence `C^∞`, and
`ball_estimate` applies on every ball `B_r(x₀) ⊆ Ω` on which `B ≠ 0` and `R(B) ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.ball_estimate {Ω : Set Space}
    {B : Space → Space} (hB : VacuumField Ω B) {x₀ : Space} {r : ℝ} (hr : 0 < r)
    (hU : ball x₀ r ⊆ Ω) (hB0 : ∀ x ∈ ball x₀ r, B x ≠ 0)
    (hR : ∀ x ∈ ball x₀ r, rankForm B x ≠ 0) :
    ∃ C : ℝ, ∀ (ξ : Space → Space) (ψ : Space → ℝ) (L : NNReal) (δ : ℝ),
      ContDiffOn ℝ 1 ξ (ball x₀ r) → ContDiffOn ℝ 1 ψ (ball x₀ r) → ‖ξ x₀‖ = 1 →
      LipschitzOnWith L ξ (ball x₀ r) →
      (∀ x ∈ ball x₀ r, |fieldDiv ξ x| ≤ δ) →
      (∀ x ∈ ball x₀ r, ‖errE B ξ ψ x‖ ≤ δ) →
      (∀ x ∈ ball x₀ r, |fderiv ℝ (fun y => ‖B y‖) x (ξ x)| ≤ δ) →
      1 - L * r ≤ C * δ :=
  QSRank.ball_estimate hr
    ((hB.analyticOnNhd.mono hU).contDiffOn isOpen_ball.uniqueDiffOn) hB0 hR

end PlasmaLean.Fields.QSRank
