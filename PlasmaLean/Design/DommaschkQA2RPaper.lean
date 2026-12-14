/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2R
public import PlasmaLean.Design.DommaschkQA2RPaperData
public import PlasmaLean.Certificates.KernelFact
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# `field candidate` is the QA2R field of the exterior-rigidity paper

The exterior-rigidity paper (Appendix A) defines the QA2R field in cylindrical coordinates as
`B = ∇(φ + Σ_k a_k V_k)`, `V_k = trig_k(m_k φ) Σ c R^p (ln R)^i z^j`, with the data of its
ancillary file `qa2r_field.txt`, transcribed line by line in `DommaschkQA2RPaperData`
(`paperRec`). Here:

* `Vpaper k = cylPotential …`: the potential `V_k` read literally, with `R = √(x² + y²)` and
  `φ = arg (x + i y)`;
* **`Vpaper_eq`**: for every `k` with `a_k ≠ 0`, `V_k = scale_k · eval (P k)` on
  `D_* = {x² + y² > 0}` (kernel check `paperCheck`: the paper's potential, reduced to cylindrical
  monomials by `CylAlgebra.cylPotential_eq_of_check`, has the same normal form as `P k`);
* **`paperA_eq`**: the paper's coefficients `a_k` are `candidate k`;
* **`field_eq_paper`**: on `D_*`,
  `field candidate y = toroidal y + Σ_k a_k ∇V_k(y)`, with
  `toroidal y = (−y, x, 0)/(x² + y²)` (`toroidal_eq`), which is `∇φ`
  (`hasGradientAt_cylPhi`, off the cut of `arg`).
-/

open scoped RealInnerProductSpace

public section
noncomputable section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields PlasmaLean.Fields.CylAlgebra PlasmaLean.Vacuum WithLp InnerProductSpace

/-- The paper's coefficient `a_k`. -/
@[expose] def paperA (k : Fin 42) : ℚ := (paperRec k).a

/-- **The paper's potential `V_k = trig_k(m_k φ) Σ c R^p (ln R)^i z^j`**, read literally. -/
@[expose] def Vpaper (k : Fin 42) (y : Space) : ℝ :=
  cylPotential (paperRec k).cosine (paperRec k).m (paperRec k).terms y

/-- The agreement check of record `k` with `scale k · P k` (vacuous when `a_k = 0`). -/
@[expose] def paperCheck (k : Fin 42) : Bool :=
  ((paperRec k).a == 0) ||
    potCheck (paperRec k).cosine (paperRec k).m (paperRec k).terms (paperL k) (scale k) (P k)

/-- **Kernel check**: every potential with `a_k ≠ 0` agrees with PlasmaLean's encoding. -/
theorem paperCheck_all : ∀ k : Fin 42, paperCheck k = true := by kernel_fact

/-- **The paper's coefficients are PlasmaLean's.** -/
theorem paperA_eq : ∀ k : Fin 42, paperA k = candidate k := by kernel_fact

/-- **`V_k = scale_k · eval (P k)` on `D_*`** for every `k` with `a_k ≠ 0`. -/
theorem Vpaper_eq {k : Fin 42} (hk : paperA k ≠ 0) {y : Space} (hy : y ∈ CylAlgebra.domain) :
    Vpaper k y = V k y := by
  have h := paperCheck_all k
  simp only [paperCheck, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h hk
  · exact cylPotential_eq_of_check h hy

/-- The toroidal field is `(−y, x, 0)/(x² + y²)`. -/
theorem toroidal_eq (y : Space) :
    RationalStellarator.toroidal y =
      toLp 2 ![-y 1 / (y 0 ^ 2 + y 1 ^ 2), y 0 / (y 0 ^ 2 + y 1 ^ 2), 0] := by
  simp [RationalStellarator.toroidal, RationalStellarator.winv, RationalStellarator.r2,
    div_eq_mul_inv]

/-- **`∇V_k = scale_k ∇ eval (P k)`** on `D_*`, for `a_k ≠ 0`. -/
theorem gradient_Vpaper {k : Fin 42} (hk : paperA k ≠ 0) {y : Space}
    (hy : y ∈ CylAlgebra.domain) :
    gradient (Vpaper k) y = (scale k : ℝ) • gradField (P k) y := by
  have hev : Vpaper k =ᶠ[nhds y] V k :=
    Filter.eventually_of_mem (isOpen_domain.mem_nhds hy) fun z hz => Vpaper_eq hk hz
  rw [hev.gradient_eq]
  have hg : HasGradientAt (V k) ((scale k : ℝ) • gradField (P k) y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_V k hy).congr_fderiv ?_
    ext v
    simp
  exact hg.gradient

/-- **`field candidate` is the paper's QA2R field**: on `D_* = {x² + y² > 0}`,
`B = ∇φ + Σ_k a_k ∇V_k` with `∇φ = (−y, x, 0)/(x² + y²)` (`toroidal_eq`,
`hasGradientAt_cylPhi`), `a_k = paperA k` and `V_k = Vpaper k` read literally from the paper's
data. -/
theorem field_eq_paper {y : Space} (hy : y ∈ CylAlgebra.domain) :
    field candidate y =
      RationalStellarator.toroidal y + ∑ k, (paperA k : ℝ) • gradient (Vpaper k) y := by
  rw [field]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : paperA k = 0
  · have hc : candidate k = 0 := by rw [← paperA_eq k, hk]
    simp [hk, hc]
  · rw [gradient_Vpaper hk hy, smul_smul, paperA_eq k]
    push_cast; rfl

/-! ## `∇φ` -/

theorem cplx_eq (y : Space) : cplx y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cplx]

theorem hasFDerivAt_cplx (y : Space) :
    HasFDerivAt cplx (Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1) : Space →L[ℝ] ℂ) y := by
  have h : cplx = ⇑(Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
      Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1) : Space →L[ℝ] ℂ) := by
    funext z
    rw [cplx_eq]
    simp [mul_comm]
  rw [h]
  exact ContinuousLinearMap.hasFDerivAt _

/-- **`∇φ = (−y, x, 0)/(x² + y²)`**, where `φ = arg (x + i y)` is smooth (off the cut
`{y = 0, x ≤ 0}`). -/
theorem hasGradientAt_cylPhi {y : Space} (hy : cplx y ∈ Complex.slitPlane) :
    HasGradientAt cylPhi (RationalStellarator.toroidal y) y := by
  have hlog := ((Complex.hasStrictDerivAt_log hy).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp
    y (hasFDerivAt_cplx y)
  have him := Complex.imCLM.hasFDerivAt.comp y hlog
  have hfun : cylPhi = fun z => Complex.im (Complex.log (cplx z)) := by
    funext z; rw [Complex.log_im]; rfl
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  refine him.congr_fderiv ?_
  have hr : (y 0) ^ 2 + (y 1) ^ 2 ≠ 0 := by
    intro h0
    have h0' : y 0 = 0 ∧ y 1 = 0 := ⟨by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)],
      by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]⟩
    exact Complex.slitPlane_ne_zero hy (by apply Complex.ext <;> simp [cplx, h0'.1, h0'.2])
  ext v
  simp [toroidal_eq, PiLp.inner_apply, Fin.sum_univ_three, cplx, Complex.inv_im,
    Complex.inv_re, Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
  field_simp

end PlasmaLean.Design.DommaschkQA2R
