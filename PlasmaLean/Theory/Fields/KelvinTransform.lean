/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PotentialTheory
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The Kelvin transform in ℝ³

Part of Q-40 (N-219). For `u : ℝ³ → ℝ` put `I y = y / ‖y‖²` (the inversion in the unit sphere,
`EuclideanGeometry.inversion 0 1`) and `K u y = ‖y‖⁻¹ u (I y)`.

* `fderiv_fderiv_comp_apply`: the second-derivative chain rule
  `D²(u ∘ g)(h, k) = D²u(Dg k, Dg h) + Du(D²g(h, k))`.
* `laplacian_comp_inv`: `Δ (u ∘ I) y = ‖y‖⁻⁴ Δu (I y) + Du (I y) (Δ I y)`, using that
  `DI(y) = ‖y‖⁻² R` with `R` a reflection, which maps an orthonormal basis to one.
* `laplacian_inv`: the vector Laplacian of the inversion, `Δ I y = −2 ‖y‖⁻⁴ y`.
* `laplacian_kelvin`: **`Δ (K u) y = ‖y‖⁻⁵ Δu (I y)`**.
* `harmonicAt_kelvin`: if `u` is harmonic on an open set containing `I y` (`y ≠ 0`), then `K u`
  is harmonic at `y`.
-/

open Set Metric InnerProductSpace Filter Topology
open scoped Laplacian RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Potential

/-- The inversion in the unit sphere, `y ↦ y / ‖y‖²`. -/
def inv (y : E3) : E3 := EuclideanGeometry.inversion 0 1 y

theorem inv_eq (y : E3) : inv y = ‖y‖ ^ (-2 : ℝ) • y := by
  rw [inv, EuclideanGeometry.inversion]
  simp only [dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, one_div]
  congr 1
  rw [Real.rpow_neg (norm_nonneg y), inv_pow]
  norm_cast

/-- The Kelvin transform `K u y = ‖y‖⁻¹ u (I y)`. -/
def kelvin (u : E3 → ℝ) (y : E3) : ℝ := ‖y‖ ^ (-1 : ℝ) * u (inv y)

/-! ## Second-derivative chain rule -/

theorem fderiv_fderiv_comp_apply {u : E3 → ℝ} {g : E3 → E3} {y : E3}
    (hu : ContDiffAt ℝ 2 u (g y)) (hg : ContDiffAt ℝ 2 g y) (h k : E3) :
    fderiv ℝ (fun z => fderiv ℝ (u ∘ g) z h) y k =
      fderiv ℝ (fderiv ℝ u) (g y) (fderiv ℝ g y k) (fderiv ℝ g y h) +
        fderiv ℝ u (g y) (fderiv ℝ (fun z => fderiv ℝ g z h) y k) := by
  have hgc : ContinuousAt g y := hg.continuousAt
  have hu' : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u (g z) :=
    hgc.eventually (hu.eventually (by simp))
  have hg' : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 g z := hg.eventually (by simp)
  have hev : (fun z => fderiv ℝ (u ∘ g) z h) =ᶠ[𝓝 y]
      fun z => fderiv ℝ u (g z) (fderiv ℝ g z h) := by
    filter_upwards [hu', hg'] with z hz1 hz2
    rw [fderiv_comp z (hz1.differentiableAt (by simp)) (hz2.differentiableAt (by simp))]
    rfl
  rw [hev.fderiv_eq]
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) (g y) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun z => fderiv ℝ u (g z))
      ((fderiv ℝ (fderiv ℝ u) (g y)).comp (fderiv ℝ g y)) y :=
    hDu.hasFDerivAt.comp y (hg.differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (fun z => fderiv ℝ g z h) (fderiv ℝ (fun z => fderiv ℝ g z h) y) y :=
    (hDg.clm_apply (differentiableAt_const h)).hasFDerivAt
  rw [(hA.clm_apply hb).fderiv]
  simp [add_comm]

/-! ## The Laplacian of a composition with the inversion -/

/-- The reflection part of `DI(y)`. -/
abbrev refl (y : E3) : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ y)ᗮ.reflection

theorem fderiv_inv {y : E3} (hy : y ≠ 0) :
    fderiv ℝ inv y = (‖y‖ ^ (-2 : ℝ)) • ((refl y : E3 →L[ℝ] E3)) := by
  have h : HasFDerivAt inv _ y :=
    EuclideanGeometry.hasFDerivAt_inversion (c := (0 : E3)) (R := 1) hy
  rw [h.fderiv]
  simp only [sub_zero, dist_zero_right]
  congr 1
  rw [Real.rpow_neg (norm_nonneg y), div_pow, one_pow, one_div]
  norm_cast

theorem inv_contDiffAt {y : E3} (hy : y ≠ 0) : ContDiffAt ℝ 2 inv y := by
  have : inv = fun z : E3 => ‖z‖ ^ (-2 : ℝ) • z := funext inv_eq
  rw [this]
  exact ((contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id

/-- `Δ (u ∘ I) y = ‖y‖⁻⁴ Δu (I y) + Du (I y) (Δ I y)`. -/
theorem laplacian_comp_inv {u : E3 → ℝ} {y : E3} (hy : y ≠ 0) (hu : ContDiffAt ℝ 2 u (inv y)) :
    Δ (u ∘ inv) y = (‖y‖ ^ (-2 : ℝ)) ^ 2 * Δ u (inv y) + fderiv ℝ u (inv y) (Δ inv y) := by
  set b := stdOrthonormalBasis ℝ E3
  have hg := inv_contDiffAt hy
  have hw : ContDiffAt ℝ 2 (u ∘ inv) y := hu.comp y hg
  have hwD : DifferentiableAt ℝ (fderiv ℝ (u ∘ inv)) y :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgD : DifferentiableAt ℝ (fderiv ℝ inv) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have huD : DifferentiableAt ℝ (fderiv ℝ u) (inv y) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hwD,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hgD]
  simp_rw [fderiv_fderiv_comp_apply hu hg]
  rw [Finset.sum_add_distrib, map_sum]
  congr 1
  -- the second-order part: the reflection maps `b` to an orthonormal basis
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (b.map (refl y)) huD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_inv hy]
  simp only [FunLike.coe_smul, Pi.smul_apply, OrthonormalBasis.map_apply,
    map_smul, smul_eq_mul]
  rw [fderiv_clm_apply huD (differentiableAt_const _)]
  simp
  ring

/-! ## The vector Laplacian of the inversion -/

theorem laplacian_id_eq_zero (y : E3) : Δ (fun z : E3 => z) y = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : E3 => z)) y := by
    have : fderiv ℝ (fun z : E3 => z) = fun _ => ContinuousLinearMap.id ℝ E3 :=
      funext fun _ => fderiv_id
    rw [this]; exact differentiableAt_const _
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ E3) hd]
  simp [fderiv_fun_id]

theorem gradient_norm_rpow {p : ℝ} {y : E3} (hy : y ≠ 0) :
    ∇ (fun z : E3 => ‖z‖ ^ p) y = (p * ‖y‖ ^ (p - 2)) • y := by
  rw [gradient, TauCeti.fderiv_norm_rpow_of_ne p hy, map_smul]
  have : innerSL ℝ y = toDual ℝ E3 y := by ext v; simp
  rw [this, LinearIsometryEquiv.symm_apply_apply]

/-- **`Δ I y = −2 ‖y‖⁻⁴ y`** in ℝ³. -/
theorem laplacian_inv {y : E3} (hy : y ≠ 0) :
    Δ inv y = (-2 * ‖y‖ ^ (-4 : ℝ)) • y := by
  have hf : ContDiffAt ℝ 2 (fun z : E3 => ‖z‖ ^ (-2 : ℝ)) y :=
    (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
  have : inv = fun z : E3 => ‖z‖ ^ (-2 : ℝ) • z := funext inv_eq
  rw [this, hf.laplacian_fun_smul (g := fun z : E3 => z) contDiffAt_id, laplacian_id_eq_zero,
    gradient_norm_rpow hy, TauCeti.laplacian_norm_rpow_of_ne _ hy, finrank_euclideanSpace_fin]
  simp only [smul_zero, zero_add, fderiv_fun_id, ContinuousLinearMap.id_apply, smul_smul]
  rw [← add_smul]
  congr 1
  norm_num
  ring

/-! ## The Kelvin transform -/

theorem harmonicAt_inv_norm' {y : E3} (hy : y ≠ 0) :
    HarmonicAt (fun z : E3 => ‖z‖ ^ (-1 : ℝ)) y := harmonicAt_inv_norm hy

/-- **The Kelvin identity**: `Δ (K u) y = ‖y‖⁻⁵ Δu (I y)`. -/
theorem laplacian_kelvin {u : E3 → ℝ} {y : E3} (hy : y ≠ 0) (hu : ContDiffAt ℝ 2 u (inv y)) :
    Δ (kelvin u) y = ‖y‖ ^ (-5 : ℝ) * Δ u (inv y) := by
  have hφ := harmonicAt_inv_norm hy
  have hw : ContDiffAt ℝ 2 (u ∘ inv) y := hu.comp y (inv_contDiffAt hy)
  have hk : kelvin u = fun z => ‖z‖ ^ (-1 : ℝ) * (u ∘ inv) z := rfl
  rw [hk, hφ.1.laplacian_fun_mul hw, laplacian_comp_inv hy hu, hφ.2.eq_of_nhds,
    gradient_norm_rpow hy, laplacian_inv hy]
  -- the gradient term: `⟪∇φ, ∇w⟫ = Dw (∇φ)`, and `DI(y) y = −‖y‖⁻² y`
  have hDw : fderiv ℝ (u ∘ inv) y = (fderiv ℝ u (inv y)).comp (fderiv ℝ inv y) :=
    fderiv_comp y (hu.differentiableAt (by simp)) ((inv_contDiffAt hy).differentiableAt (by simp))
  have hrefl : (refl y) y = -y :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg y
  have hgrad : ⟪((-1 : ℝ) * ‖y‖ ^ ((-1 : ℝ) - 2)) • y, ∇ (u ∘ inv) y⟫ =
      ‖y‖ ^ ((-1 : ℝ) - 2) * ‖y‖ ^ (-2 : ℝ) * fderiv ℝ u (inv y) y := by
    have hr : ((refl y : E3 →L[ℝ] E3)) y = -y := hrefl
    rw [real_inner_comm, gradient, toDual_symm_apply, hDw, ContinuousLinearMap.comp_apply,
      fderiv_inv hy]
    simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, hr, map_neg,
      smul_eq_mul]
    ring
  rw [hgrad]
  simp only [smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, map_smul]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have e1 : (‖y‖ ^ (-2 : ℝ)) ^ 2 = ‖y‖ ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  have e2 : ‖y‖ ^ (-1 : ℝ) * ‖y‖ ^ (-4 : ℝ) = ‖y‖ ^ (-5 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  have e3 : ‖y‖ ^ ((-1 : ℝ) - 2) * ‖y‖ ^ (-2 : ℝ) = ‖y‖ ^ (-5 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  rw [e1, e3]
  linear_combination (Δ u (inv y)) * e2 - 2 * fderiv ℝ u (inv y) y * e2

/-- **The Kelvin transform of a harmonic function is harmonic.** If `u` is harmonic on an open
set `S` and `y ≠ 0` with `I y ∈ S`, then `K u` is harmonic at `y`. -/
theorem harmonicAt_kelvin {u : E3 → ℝ} {S : Set E3} (hS : IsOpen S) (hu : HarmonicOnNhd u S)
    {y : E3} (hy : y ≠ 0) (hyS : inv y ∈ S) : HarmonicAt (kelvin u) y := by
  have hinvc : ContinuousAt inv y := (inv_contDiffAt hy).continuousAt
  have hev : ∀ᶠ z in 𝓝 y, z ≠ 0 ∧ inv z ∈ S :=
    Filter.Eventually.and (isOpen_compl_singleton.mem_nhds (show y ∈ ({0}ᶜ : Set E3) from hy))
      (hinvc.preimage_mem_nhds (hS.mem_nhds hyS))
  refine ⟨?_, ?_⟩
  · exact (harmonicAt_inv_norm hy).1.mul ((hu _ hyS).1.comp y (inv_contDiffAt hy))
  · filter_upwards [hev] with z hz
    rw [laplacian_kelvin hz.1 (hu _ hz.2).1, (hu _ hz.2).2.eq_of_nhds]
    simp

end PlasmaLean.Potential
