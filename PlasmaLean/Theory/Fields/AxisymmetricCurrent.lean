/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.CircularLoopQS
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Axisymmetric azimuthal currents (paper, Example [loop], structural part)

Source: the paper's Example [loop]: for `J = j(R, z) e_φ` the vector potential of
Proposition [currents] has the form `A = A_φ e_φ`; with `P = R A_φ = ⟪A, K⟫` and `K = R e_φ`
one has `B × K = -∇P`, and `ξ = K`, `ψ = P` give weak quasisymmetry away from the axis and the
zeros of `B`.

We take the vector potential to be the Newton potential
`A = (μ₀ / 4π) ∫ J(y) / |x - y| dy`, written as the convolution of the locally integrable kernel
`|z|⁻¹` with `J`. For a compactly supported `C^n` current, `A` is `C^n` on all of space
(Mathlib's differentiation of convolutions), so the statements below hold inside the conductor
as well as outside it.

* `newtonPotential_comp`: `A` inherits any isometric symmetry of `J`;
* `newtonPotential_cyl`: rotation invariance and the reflection `y ↦ (y₀, -y₁, y₂)` give
  `A = A_φ e_φ`;
* `cross_fieldCurl_rotGen`: `B × K = -∇P` for any rotation-equivariant `C¹` potential;
* `fieldCurl_rot`: `B = curl A` is rotation-equivariant;
* `weakQS_of_rot`, `weakQS_newtonPotential`: weak quasisymmetry with `ξ = K`, `ψ = P` off the
  axis and the zeros of `B` (for a `C²` current, so that `B` is differentiable);
* `rotEquivariant_of_azimuthal`, `reflOdd_of_azimuthal`: `J = g • K` with `g` axisymmetric and
  even in `y₁` has both symmetries.

The paper assumes `j ∈ C¹`; the identity `B × K = -∇P` is proved here for `C¹` currents, and the
weak-QS statement (which needs `∇|B|`) for `C²` currents.
-/

open scoped RealInnerProductSpace Gradient Convolution
open Set MeasureTheory Filter Real

public section
noncomputable section

namespace PlasmaLean.Fields.Axisym

open PlasmaLean.Geometry PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Fields.Loop WithLp
  Matrix

/-! ## The Newton potential -/

/-- The Newton kernel `|z|⁻¹` is locally integrable in three dimensions. -/
theorem locallyIntegrable_invNorm : LocallyIntegrable (fun z : Space => ‖z‖⁻¹) volume := by
  have hm : Measurable fun z : Space => ‖z‖⁻¹ := by fun_prop
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (ae_of_all _ fun z => ?_) hm.aestronglyMeasurable
  rw [Real.rpow_neg_one, one_mul, norm_inv, norm_norm]

/-- **The Newton potential** `A = (μ₀/4π) |·|⁻¹ ⋆ J` of a current density `J`. -/
def newtonPotential (μ₀ : ℝ) (J : Space → Space) : Space → Space :=
  (μ₀ / (4 * π)) • ((fun z : Space => ‖z‖⁻¹) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] J)

theorem newtonPotential_apply (μ₀ : ℝ) (J : Space → Space) (x : Space) :
    newtonPotential μ₀ J x = (μ₀ / (4 * π)) • ∫ y, ‖x - y‖⁻¹ • J y := by
  rw [newtonPotential, Pi.smul_apply, convolution_eq_swap]
  rfl

/-- A compactly supported `C^n` current has a `C^n` Newton potential. -/
theorem contDiff_newtonPotential {n : ℕ∞} (μ₀ : ℝ) {J : Space → Space} (hJ : ContDiff ℝ n J)
    (hc : HasCompactSupport J) : ContDiff ℝ n (newtonPotential μ₀ J) :=
  (hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_invNorm
    hJ).const_smul (μ₀ / (4 * π))

/-- **Symmetries pass from `J` to `A`.** If an isometry `R` satisfies `J ∘ R = T ∘ J` for an
isometry `T`, then `A ∘ R = T ∘ A`. -/
theorem newtonPotential_comp (μ₀ : ℝ) {J : Space → Space} (R T : Space ≃ₗᵢ[ℝ] Space)
    (hJ : ∀ y, J (R y) = T (J y)) (x : Space) :
    newtonPotential μ₀ J (R x) = T (newtonPotential μ₀ J x) := by
  rw [newtonPotential_apply, newtonPotential_apply, map_smul]
  congr 1
  rw [← (R.measurePreserving).integral_comp R.toHomeomorph.measurableEmbedding]
  have e : ∀ y, ‖R x - R y‖⁻¹ • J (R y) = T.toContinuousLinearEquiv.toContinuousLinearMap
      (‖x - y‖⁻¹ • J y) := fun y => by
    rw [← map_sub, LinearIsometryEquiv.norm_map, hJ, map_smul]
    rfl
  simp only [e]
  exact ContinuousLinearMap.integral_comp_comm' _ T.antilipschitzWith _

/-! ## Rotations and the reflection `y₁ ↦ -y₁` -/

/-- Equivariance under the rotations about the `z`-axis. -/
def RotEquivariant (A : Space → Space) : Prop := ∀ θ y, A (rot θ y) = rot θ (A y)

/-- The matrix of the reflection `y₁ ↦ -y₁`. -/
def reflM : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]

theorem reflM_orth : reflMᵀ * reflM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflM, Matrix.mul_apply, Fin.sum_univ_three]

theorem reflM_orth' : reflM * reflMᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflM, Matrix.mul_apply, Fin.sum_univ_three]

/-- The reflection `S y = (y₀, -y₁, y₂)` in the plane `y = 0`. -/
def reflY : Space ≃ₗᵢ[ℝ] Space := PoleJet.matIso reflM reflM_orth reflM_orth'

theorem reflY_apply (y : Space) : reflY y 0 = y 0 ∧ reflY y 1 = -y 1 ∧ reflY y 2 = y 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change (reflM *ᵥ WithLp.ofLp y) _ = _
    simp [reflM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Oddness under the reflection: `J ∘ S = -S ∘ J`, as for an azimuthal field. -/
def ReflOdd (A : Space → Space) : Prop := ∀ y, A (reflY y) = -reflY (A y)

theorem newtonPotential_rot (μ₀ : ℝ) {J : Space → Space} (hJ : RotEquivariant J) :
    RotEquivariant (newtonPotential μ₀ J) :=
  fun θ x => newtonPotential_comp μ₀ (rot θ) (rot θ) (hJ θ) x

theorem newtonPotential_refl (μ₀ : ℝ) {J : Space → Space} (hJ : ReflOdd J) :
    ReflOdd (newtonPotential μ₀ J) := fun x =>
  newtonPotential_comp μ₀ reflY (reflY.trans (LinearIsometryEquiv.neg ℝ)) hJ x

theorem rot_rotGen (θ : ℝ) (x : Space) : rot θ (rotGen x) = rotGen (rot θ x) := by
  have h2 : rot θ (basis 2) = basis 2 := space_ext (by simp [rot_apply_zero])
    (by simp [rot_apply_one]) (by simp [rot_apply_two])
  change rot θ (cross (basis 2) x) = cross (basis 2) (rot θ x)
  rw [PoleJet.rotZ_cross, h2]

theorem refl_rotGen (x : Space) : rotGen (reflY x) = -reflY (rotGen x) := by
  obtain ⟨a0, a1, a2⟩ := reflY_apply x
  obtain ⟨b0, b1, b2⟩ := reflY_apply (rotGen x)
  obtain ⟨c0, c1, c2⟩ := rotGen_coords x
  obtain ⟨d0, d1, d2⟩ := rotGen_coords (reflY x)
  refine space_ext ?_ ?_ ?_ <;> simp only [PiLp.neg_apply] <;>
    simp only [d0, d1, d2, b0, b1, b2, a0, a1, c0, c1, c2] <;> ring

/-- **An azimuthal current `J = g K` with `g` axisymmetric is rotation-equivariant.** -/
theorem rotEquivariant_of_azimuthal {J : Space → Space} {g : Space → ℝ}
    (hJ : ∀ y, J y = g y • rotGen y) (hg : ∀ θ y, g (rot θ y) = g y) : RotEquivariant J :=
  fun θ y => by rw [hJ, hJ, hg, map_smul, rot_rotGen]

/-- **An azimuthal current `J = g K` with `g` even in `y₁` is odd under the reflection.** -/
theorem reflOdd_of_azimuthal {J : Space → Space} {g : Space → ℝ}
    (hJ : ∀ y, J y = g y • rotGen y) (hg : ∀ y, g (reflY y) = g y) : ReflOdd J :=
  fun y => by rw [hJ, hJ, hg, refl_rotGen, map_smul, smul_neg]

theorem rot_cylPoint (R φ z : ℝ) : cylPoint R φ z = rot φ (cylPoint R 0 z) := by
  obtain ⟨h0, h1, h2⟩ := cylPoint_coords R φ z
  obtain ⟨k0, k1, k2⟩ := cylPoint_coords R 0 z
  refine space_ext ?_ ?_ ?_
  · rw [rot_apply_zero, h0, k0, k1, cos_zero, sin_zero]; ring
  · rw [rot_apply_one, h1, k0, k1, cos_zero, sin_zero]; ring
  · rw [rot_apply_two, h2, k2]

/-- **`A = A_φ e_φ`** (paper, Example [loop]): a rotation-equivariant field that is odd under
the reflection `y₁ ↦ -y₁` is a multiple of `K = R e_φ` at every point off the axis, the
multiple depending only on `(R, z)`. -/
theorem azimuthal_of_symm {A : Space → Space} (hrot : RotEquivariant A) (hrefl : ReflOdd A)
    {R : ℝ} (hR : R ≠ 0) (φ z : ℝ) :
    A (cylPoint R φ z) = (A (cylPoint R 0 z) 1 / R) • rotGen (cylPoint R φ z) := by
  obtain ⟨k0, k1, k2⟩ := cylPoint_coords R 0 z
  rw [cos_zero, mul_one, sin_zero, mul_zero] at *
  set x := cylPoint R 0 z
  have hx : reflY x = x := by
    obtain ⟨a0, a1, a2⟩ := reflY_apply x
    refine space_ext a0 ?_ a2
    rw [a1, k1]; simp
  have hA := hrefl x
  rw [hx] at hA
  obtain ⟨b0, -, b2⟩ := reflY_apply (A x)
  have e0 : A x 0 = 0 := by
    have := congrArg (fun v : Space => v 0) hA
    simp only [PiLp.neg_apply, b0] at this
    linarith
  have e2 : A x 2 = 0 := by
    have := congrArg (fun v : Space => v 2) hA
    simp only [PiLp.neg_apply, b2] at this
    linarith
  have hAx : A x = (A x 1 / R) • rotGen x := by
    obtain ⟨c0, c1, c2⟩ := rotGen_coords x
    refine space_ext ?_ ?_ ?_ <;> simp only [PiLp.smul_apply, smul_eq_mul, c0, c1, c2, k0, k1]
    · rw [e0]; ring
    · field_simp
    · rw [e2]; ring
  conv_lhs => rw [rot_cylPoint, hrot, hAx]
  rw [map_smul, rot_rotGen, ← rot_cylPoint]

/-! ## `B × K = -∇P` for an equivariant potential -/

variable {A : Space → Space}

/-- The flux `P = ⟪A, K⟫ = R A_φ`. -/
def flux (A : Space → Space) (x : Space) : ℝ := ⟪A x, rotGen x⟫

/-- The infinitesimal equivariance `DA·K = e_z × A`. -/
theorem fderiv_rotGen (hA : RotEquivariant A) {x : Space} (hd : DifferentiableAt ℝ A x) :
    fderiv ℝ A x (rotGen x) = rotGen (A x) := by
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt (PoleJet.hasDerivAt_rotZ x)
    (PoleJet.rotZ_zero x).symm
  have heq : (A ∘ fun θ => PoleJet.rotZ θ x) = fun θ => PoleJet.rotZ θ (A x) :=
    funext fun θ => hA θ x
  rw [heq] at h1
  exact h1.unique (PoleJet.hasDerivAt_rotZ _)

theorem hasFDerivAt_flux {x : Space} (hd : DifferentiableAt ℝ A x) :
    HasFDerivAt (flux A)
      ((fderivInnerCLM ℝ (A x, crossBilinear (basis 2) x)).comp
        ((fderiv ℝ A x).prod (crossBilinear (basis 2)))) x :=
  hd.hasFDerivAt.inner ℝ (crossBilinear (basis 2)).hasFDerivAt

/-- **`∇P = K × B`.** -/
theorem gradient_flux (hA : RotEquivariant A) {x : Space} (hd : DifferentiableAt ℝ A x) :
    ∇ (flux A) x = cross (rotGen x) (Vacuum.fieldCurl A x) := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← fderiv_apply_eq_inner', (hasFDerivAt_flux hd).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  have h1 := Forms.inner_sub_inner_eq_curlOp (fderiv ℝ A x) v (rotGen x)
  rw [fderiv_rotGen hA hd, inner_cross_cyc] at h1
  have h2 := inner_cross_ez_add (A x) v
  change ⟪A x, cross (basis 2) v⟫ + ⟪fderiv ℝ A x v, rotGen x⟫ = _
  rw [Vacuum.fieldCurl]
  linarith

/-- **`B × K = -∇P`** (paper, Example [loop]) for `B = curl A`, at every point where the
rotation-equivariant potential `A` is differentiable. -/
theorem cross_fieldCurl_rotGen (hA : RotEquivariant A) {x : Space}
    (hd : DifferentiableAt ℝ A x) :
    cross (Vacuum.fieldCurl A x) (rotGen x) = -∇ (flux A) x := by
  rw [gradient_flux hA hd, cross_anticomm'']

/-! ## `B` is rotation-equivariant -/

theorem eq_of_inner_cross {u u' : Space} (h : ∀ v w, ⟪u, cross v w⟫ = ⟪u', cross v w⟫) :
    u = u' := by
  have h0 := h (basis 1) (basis 2)
  have h1 := h (basis 2) (basis 0)
  have h2 := h (basis 0) (basis 1)
  simp only [Fin.isValue, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    QSLinear.cross_apply_zero, PiLp.single_eq_same, mul_one, ne_eq, Fin.reduceEq,
    not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, sub_zero, one_mul,
    QSLinear.cross_apply_one, zero_ne_one, sub_self, zero_mul, add_zero,
    QSLinear.cross_apply_two, one_ne_zero, zero_add] at h0 h1 h2
  exact space_ext h0 h1 h2

/-- `curl (R L R⁻¹) = R curl L` for a rotation `R` (an isometry commuting with `×`). -/
theorem curlOp_conj (R : Space ≃ₗᵢ[ℝ] Space) (hR : ∀ a b, R (cross a b) = cross (R a) (R b))
    (L : Space →L[ℝ] Space) :
    Vacuum.curlOp ((R.toContinuousLinearEquiv.toContinuousLinearMap.comp L).comp
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap) = R (Vacuum.curlOp L) := by
  refine eq_of_inner_cross fun v w => ?_
  have hs : ∀ a b, cross (R.symm a) (R.symm b) = R.symm (cross a b) := fun a b => by
    apply R.injective
    rw [hR, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hi : ∀ a b, ⟪R a, b⟫ = ⟪a, R.symm b⟫ := fun a b => by
    conv_lhs => rw [← LinearIsometryEquiv.apply_symm_apply R b]
    exact LinearIsometryEquiv.inner_map_map R a _
  rw [← Forms.inner_sub_inner_eq_curlOp]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  change ⟪R (L (R.symm v)), w⟫ - ⟪R (L (R.symm w)), v⟫ = _
  rw [hi, hi, Forms.inner_sub_inner_eq_curlOp, hs, ← hi]

/-- **`B = curl A` commutes with rotations** when `A` does. -/
theorem fieldCurl_rot (hA : RotEquivariant A) (hd : Differentiable ℝ A) (θ : ℝ) (x : Space) :
    Vacuum.fieldCurl A (rot θ x) = rot θ (Vacuum.fieldCurl A x) := by
  set R := rot θ
  have hconj : A = fun y => R (A (R.symm y)) := funext fun y => by
    rw [← hA, LinearIsometryEquiv.apply_symm_apply]
  have hD : HasFDerivAt (fun y => R (A (R.symm y)))
      ((R.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ A x)).comp
        R.symm.toContinuousLinearEquiv.toContinuousLinearMap) (R x) := by
    have h1 : HasFDerivAt (fun y => R.symm y)
        R.symm.toContinuousLinearEquiv.toContinuousLinearMap (R x) :=
      R.symm.toContinuousLinearEquiv.hasFDerivAt
    have h2 : HasFDerivAt A (fderiv ℝ A x) (R.symm (R x)) := by
      rw [LinearIsometryEquiv.symm_apply_apply]; exact (hd x).hasFDerivAt
    exact R.toContinuousLinearEquiv.hasFDerivAt.comp (R x) (h2.comp (R x) h1)
  rw [Vacuum.fieldCurl, Vacuum.fieldCurl]
  conv_lhs => rw [hconj, hD.fderiv]
  exact curlOp_conj R (PoleJet.rotZ_cross θ) _

/-! ## Weak quasisymmetry -/

theorem differentiable_fieldCurl (hA2 : ContDiff ℝ 2 A) :
    Differentiable ℝ (Vacuum.fieldCurl A) := by
  have hD : Differentiable ℝ (fderiv ℝ A) :=
    (hA2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : Vacuum.fieldCurl A = fun x => curlCLM (fderiv ℝ A x) := funext fun x => by
    rw [Vacuum.fieldCurl, Forms.curlOp_eq_curl]; rfl
  rw [e]
  exact fun x => curlCLM.differentiableAt.comp x (hD x)

/-- The region off the axis and off the zeros of `B = curl A`. -/
def symRegion (A : Space → Space) : Set Space :=
  {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧ Vacuum.fieldCurl A x ≠ 0}

/-- **Weak quasisymmetry of an axisymmetric field** (paper, Example [loop]): for a
rotation-equivariant `C²` potential `A`, the field `B = curl A` is weakly quasisymmetric with
`ξ = K` and `ψ = P = ⟪A, K⟫` off the axis and the zeros of `B`. -/
theorem weakQS_of_rot (hA : RotEquivariant A) (hA2 : ContDiff ℝ 2 A) :
    WeakQS (Vacuum.fieldCurl A) rotGen (flux A) (symRegion A) where
  normB_diff x hx := (differentiable_fieldCurl hA2 x).norm ℝ hx.2
  xi_diff x _ := rotGen_differentiableAt x
  psi_diff x _ := (hasFDerivAt_flux ((hA2.differentiable (by norm_num)) x)).differentiableAt
  xi_ne x hx := rotGen_ne_zero hx.1
  div_free x _ := rotGen_divergence x
  cross_eq x _ := cross_fieldCurl_rotGen hA ((hA2.differentiable (by norm_num)) x)
  qs x hx := qsError_eq_zero_of_invariant (fun θ => PoleJet.rotZ θ x) (PoleJet.rotZ_zero x)
    (PoleJet.hasDerivAt_rotZ x) ((differentiable_fieldCurl hA2 x).norm ℝ hx.2)
    fun θ => by
      change ‖Vacuum.fieldCurl A (rot θ x)‖ = _
      rw [fieldCurl_rot hA (hA2.differentiable (by norm_num)), LinearIsometryEquiv.norm_map]

/-! ## The Newton potential of an axisymmetric current -/

variable {J : Space → Space}

/-- **`B × K = -∇P` for the Newton potential of a `C¹` axisymmetric current**, everywhere,
inside the conductor as well as outside. -/
theorem cross_newtonPotential (μ₀ : ℝ) (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J)
    (hrot : RotEquivariant J) (x : Space) :
    cross (Vacuum.fieldCurl (newtonPotential μ₀ J) x) (rotGen x) =
      -∇ (flux (newtonPotential μ₀ J)) x :=
  cross_fieldCurl_rotGen (newtonPotential_rot μ₀ hrot)
    ((contDiff_newtonPotential μ₀ hJ hc).differentiable (by norm_num) x)

/-- **Weak quasisymmetry for the Newton potential of a `C²` axisymmetric current**, off the
axis and the zeros of `B`, inside the conductor as well as outside. -/
theorem weakQS_newtonPotential (μ₀ : ℝ) (hJ : ContDiff ℝ 2 J) (hc : HasCompactSupport J)
    (hrot : RotEquivariant J) :
    WeakQS (Vacuum.fieldCurl (newtonPotential μ₀ J)) rotGen (flux (newtonPotential μ₀ J))
      (symRegion (newtonPotential μ₀ J)) :=
  weakQS_of_rot (newtonPotential_rot μ₀ hrot) (contDiff_newtonPotential μ₀ hJ hc)

/-- **`A = A_φ e_φ` for the Newton potential of an azimuthal current.** -/
theorem newtonPotential_cyl (μ₀ : ℝ) (hrot : RotEquivariant J) (hrefl : ReflOdd J) {R : ℝ}
    (hR : R ≠ 0) (φ z : ℝ) :
    newtonPotential μ₀ J (cylPoint R φ z) =
      (newtonPotential μ₀ J (cylPoint R 0 z) 1 / R) • rotGen (cylPoint R φ z) :=
  azimuthal_of_symm (newtonPotential_rot μ₀ hrot) (newtonPotential_refl μ₀ hrefl) hR φ z

end PlasmaLean.Fields.Axisym
