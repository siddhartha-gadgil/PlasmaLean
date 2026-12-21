/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring

/-! # The weighted Liouville identity in the transverse plane -/

@[expose] public section
namespace PlasmaLean.Circular.FlowVariation

private theorem det_plane (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- The product of a transported density and the Jacobian determinant
has zero derivative. No invertibility of J is required. -/
theorem liouville {J : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {d : ℝ → ℝ} {t : ℝ}
    (hJ : HasDerivAt J (A.comp (J t)) t)
    (hd : HasDerivAt d (-(d t)*((A (1,0)).1+(A (0,1)).2)) t) :
    HasDerivAt (fun s => d s * (J s).det) 0 t := by
  have col (x : ℝ × ℝ) : HasDerivAt (fun s => J s x) (A (J t x)) t := by
    simpa using hJ.clm_apply (hasDerivAt_const t x)
  have p (x : ℝ × ℝ) : HasDerivAt (fun s => (J s x).1) (A (J t x)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (col x)
  have q (x : ℝ × ℝ) : HasDerivAt (fun s => (J s x).2) (A (J t x)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (col x)
  have e (x : ℝ × ℝ) : A x = x.1 • A (1,0) + x.2 • A (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  simp_rw [det_plane]
  convert hd.mul (((p (1,0)).mul (q (0,1))).sub ((p (0,1)).mul (q (1,0)))) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  rw [e (J t (1,0)),e (J t (0,1))]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end PlasmaLean.Circular.FlowVariation
