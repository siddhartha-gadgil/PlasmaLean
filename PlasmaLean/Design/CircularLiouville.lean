/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville
open Set MeasureTheory
variable {n : Type*} [Fintype n] [DecidableEq n]
private def detRows : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun A : n → n → ℝ => (Matrix.of A).det)
    exact Continuous.matrix_det (A := fun A => Matrix.of A) continuous_id

theorem jacobi {J : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun u => J u i j) ((A * J t) i j) t) :
    HasDerivAt (fun u => (J u).det) ((∑ i, A i i) * (J t).det) t := by
  have hj : HasDerivAt (fun u i j => J u i j) (fun i j => (A * J t) i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  have row (i : n) : (fun j => (A * J t) i j) = ∑ k, A i k • J t k := by
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have e : (detRows.linearDeriv (fun i j => J t i j)) (fun i j => (A * J t) i j) =
      (∑ i, A i i) * (J t).det := by
    rw [ContinuousMultilinearMap.linearDeriv_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [row]
    exact Matrix.det_updateRow_sum (J t) i (A i)
  rw [← e]
  have res := (detRows.hasFDerivAt (fun i j => J t i j)).comp_hasDerivAt t hj
  exact res

theorem unit_det {J : ℝ → Matrix n n ℝ} {A : ℝ → Matrix n n ℝ}
    (init : J 0 = 1)
    (var : ∀ t i j, HasDerivAt (fun u => J u i j) ((A t * J t) i j) t)
    (div : ∀ t, ∑ i, A t i i = 0) (t : ℝ) : (J t).det = 1 := by
  have h (u : ℝ) : HasDerivAt (fun v => (J v).det) 0 u := by
    simpa only [div,zero_mul] using jacobi (J := J) (A := A u) (var u)
  have eq (a b : ℝ) (ab : a < b) : (J b).det = (J a).det := by
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope (fun u => (J u).det) (fun _ => 0) ab
      (fun u _ => (h u).continuousAt.continuousWithinAt) (fun u _ => h u)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr ab).ne')
  rcases lt_trichotomy t 0 with l|e|g
  · rw [← eq t 0 l, init, Matrix.det_one]
  · rw [e,init,Matrix.det_one]
  · rw [eq 0 t g,init,Matrix.det_one]

abbrev jac (J : (n → ℝ) →L[ℝ] (n → ℝ)) := LinearMap.toMatrix' J.toLinearMap

theorem preserve {φ : ℝ → (n → ℝ) → n → ℝ}
    {J : ℝ → (n → ℝ) → (n → ℝ) →L[ℝ] (n → ℝ)}
    {A : ℝ → (n → ℝ) → Matrix n n ℝ}
    (init : ∀ x, jac (J 0 x) = 1)
    (var : ∀ x t i j, HasDerivAt (fun u => jac (J u x) i j)
      ((A t x * jac (J t x)) i j) t)
    (div : ∀ x t, ∑ i, A t x i i = 0)
    (t : ℝ) (bij : Function.Bijective (φ t))
    (diff : ∀ x, HasFDerivAt (φ t) (J t x) x) :
    MeasurePreserving (φ t) volume volume := by
  have det (x) : (J t x).det = 1 := by
    change LinearMap.det (J t x).toLinearMap = 1
    rw [← LinearMap.det_toMatrix']
    exact unit_det (J := fun u => jac (J u x)) (A := fun u => A u x) (init x) (var x) (div x) t
  have meas : Measurable (φ t) := (continuous_iff_continuousAt.mpr
    (fun x => (diff x).continuousAt)).measurable
  refine ⟨meas, ?_⟩
  ext s hs
  rw [Measure.map_apply meas hs]
  have ch := lintegral_abs_det_fderiv_eq_addHaar_image volume (meas hs)
    (fun x _ => (diff x).hasFDerivWithinAt) bij.1.injOn
  simpa [det, image_preimage_eq s bij.2] using ch

abbrev Phase := Fin 6 → ℝ

/-- Phase velocity with k equal to the signed field multiplier times q/m. -/
def lorentz (k : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Phase) : Phase :=
  let b := B ![x 0,x 1,x 2]
  ![x 3,x 4,x 5,k*(x 4*b 2-x 5*b 1),k*(x 5*b 0-x 3*b 2),k*(x 3*b 1-x 4*b 0)]

theorem divergence {k : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Phase}
    {A : Phase →L[ℝ] Phase} (h : HasFDerivAt (lorentz k B) A x) :
    ∑ i, jac A i i = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  let e : Phase := Pi.single i 1
  let line : ℝ → Phase := fun t => x + t • e
  have d : HasDerivAt line e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  have h0 : line 0 = x := by simp [line]
  have comp := (show HasFDerivAt (lorentz k B) A (line 0) from h0.symm ▸ h).comp_hasDerivAt 0 d
  have eq : (fun t => (lorentz k B ∘ line) t i) = fun _ => lorentz k B x i := by
    funext t
    fin_cases i <;> norm_num [lorentz,line,e,Pi.single_apply]
  have col := hasDerivAt_pi.mp comp i
  rw [eq] at col
  rw [jac,LinearMap.toMatrix'_apply]
  exact col.unique (hasDerivAt_const _ _)

def speedSq (x : Phase) := x 3*x 3 + x 4*x 4 + x 5*x 5

theorem speed {k : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : ℝ → Phase}
    (h : ∀ u, HasDerivAt x (lorentz k B (x u)) u) (t : ℝ) :
    speedSq (x t) = speedSq (x 0) := by
  have d (u : ℝ) : HasDerivAt (fun s => speedSq (x s)) 0 u := by
    have a := hasDerivAt_pi.mp (h u) 3
    have b := hasDerivAt_pi.mp (h u) 4
    have c := hasDerivAt_pi.mp (h u) 5
    convert ((a.mul a).add (b.mul b)).add (c.mul c) using 1
    · rfl
    norm_num [lorentz]
    ring
  have eq (a b : ℝ) (ab : a < b) : speedSq (x b) = speedSq (x a) := by
    obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope (fun u => speedSq (x u)) (fun _ => 0) ab
      (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr ab).ne')
  rcases lt_trichotomy t 0 with l|e|g
  · exact (eq t 0 l).symm
  · rw [e]
  · exact eq 0 t g

/-- Every measurable radial velocity weight is allowed, including a Maxwellian
and its energy weighting. Analytic flow and variational hypotheses are explicit. -/
theorem lorentz_preserves {k : ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {φ : ℝ → Phase → Phase} {J A : ℝ → Phase → Phase →L[ℝ] Phase}
    (start : ∀ x, φ 0 x = x)
    (ode : ∀ x u, HasDerivAt (fun r => φ r x) (lorentz k B (φ u x)) u)
    (init : ∀ x, jac (J 0 x) = 1)
    (lin : ∀ x u, HasFDerivAt (lorentz k B) (A u x) (φ u x))
    (var : ∀ x u i j, HasDerivAt (fun r => jac (J r x) i j)
      ((jac (A u x) * jac (J u x)) i j) u)
    (t : ℝ) (bij : Function.Bijective (φ t))
    (diff : ∀ x, HasFDerivAt (φ t) (J t x) x)
    {w : ℝ → ENNReal} (hw : Measurable w) :
    MeasurePreserving (φ t) (volume.withDensity (w ∘ speedSq))
      (volume.withDensity (w ∘ speedSq)) := by
  have mp := preserve (A := fun u x => jac (A u x)) init var
    (fun x u => divergence (lin x u)) t bij diff
  have weight : Measurable (w ∘ speedSq) := by
    apply hw.comp
    unfold speedSq
    fun_prop
  have inv : (w ∘ speedSq) ∘ φ t = w ∘ speedSq := by
    funext x
    have e := speed (x := fun r => φ r x) (ode x) t
    simp only [start] at e
    simp only [Function.comp_apply, e]
  refine ⟨mp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply mp.measurable hs, withDensity_apply _ (mp.measurable hs),
    withDensity_apply _ hs, ← (mp.restrict_preimage hs).map_eq]
  rw [lintegral_map weight mp.measurable]
  exact congrArg (fun f : Phase → ENNReal => ∫⁻ x in φ t ⁻¹' s, f x) inv.symm

end PlasmaLean.Circular.Liouville
