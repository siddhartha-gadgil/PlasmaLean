/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmoothTrace
public import PlasmaLean.Design.CircularMovingGraphReferenceSupport

/-! # Bounded spectral observation of families of tangential traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace ContDiff ComplexConjugate

private theorem load_square {h : AnglePoint → ℝ} (ch : Continuous h) :
    Summable (fun k => (realLoad h k)^2) := by
  have a : Summable (fun k => ‖loadCoeff h k‖^2) := by
    have b := (face_full (Complex.continuous_ofReal.comp ch)).summable.comp_injective
      (show Function.Injective (fun k : FaceMode => -k) from neg_injective)
    simpa only [loadCoeff,faceWave_neg,Function.comp_def,Pi.mul_def] using b
  refine (a.mul_left ((2*π)^4 * 4)).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro k
  have b : |(loadCoeff h k).re + (loadCoeff h k).im| ≤ 2 * ‖loadCoeff h k‖ :=
    (abs_add_le _ _).trans (by linarith [Complex.abs_re_le_norm (loadCoeff h k), Complex.abs_im_le_norm (loadCoeff h k)])
  have d := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at d
  unfold realLoad
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left d (sq_nonneg _)).trans_eq (by ring)

private theorem growth (k : FaceMode) :
    R k 0 ^ 2 ≤ 6 * (1 + ((k.1:ℝ)+k.2)^2 + (k.2:ℝ)^2) := by
  have bound : R k 0 ≤ 1 + |(k.1:ℝ)+k.2| + 2*|(k.2:ℝ)| := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
    have a := abs_sub ((k.1:ℝ)+k.2) (k.2:ℝ)
    rw [add_sub_cancel_right] at a
    linarith
  apply (pow_le_pow_left₀ (zero_le_one.trans (one_le k 0)) bound 2).trans
  have d (x y : ℝ) : (1+x+2*y)^2 ≤ 6*(1+x^2+y^2) := by
    nlinarith [sq_nonneg (1-x),sq_nonneg (2-y),sq_nonneg (2*x-y)]
  simpa only [sq_abs] using d |(k.1:ℝ)+k.2| |(k.2:ℝ)|

/-- Parseval followed by integration by parts in two independent directions
gives order n from n+1 classical derivatives. -/
theorem load_summable_finite (n : ℕ) {h : AnglePoint → ℝ}
    (c : ContDiff ℝ (n+1) h) (p : Periodic h) :
    Summable (fun k => (R k 0 ^ n * realLoad h k)^2) := by
  induction n generalizing h with
  | zero => simpa using load_square c.continuous
  | succ n ih =>
    have le : (2 : WithTop ℕ∞) ≤ (↑(n+1 : ℕ)+1 : WithTop ℕ∞) := by
      exact_mod_cast (show 2 ≤ n+1+1 by omega)
    have c₂ := c.of_le le
    have c₁ : ContDiff ℝ 1 h := c₂.of_le (by norm_num)
    have s := ih (c.of_le (by simp only [Nat.cast_succ]; exact le_self_add)) p
    have a (t : ℝ) : Summable (fun k : FaceMode =>
        (R (-k) 0 ^ n * realLoad (along t h) (-k))^2) := by
      have d : ContDiff ℝ (↑n+1) (along t h) :=
        (c.fderiv_right (by simp)).clm_apply contDiff_const
      exact (ih d (p.along_per c₂ t)).comp_injective neg_injective
    apply (((s.add (a 1)).add (a 0)).mul_left 6).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    simp only [realLoad_along_one c₁ p,show R (-k) 0 = R k 0 by simp [R],
      neg_neg,Prod.fst_neg,Prod.snd_neg,Int.cast_neg,mul_one,mul_zero,zero_add]
    have m := mul_le_mul_of_nonneg_right (growth k) (sq_nonneg (R k 0 ^ n * realLoad h k))
    rw [pow_succ]
    convert m using 1 <;> ring


/-- Pointwise bounded observation into a family of regular fields induces
a bounded operator on the order-18 spectral traces. -/
theorem tangent_operator {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {C K : Set Space} (i : CurvedFace) (e : Plane) (F : G → Space → Space)
    (reg : ∀ w, Reference19 C (interior K) (F w))
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (obs : ∀ q, ∃ L : G →L[ℝ] Space, ∀ w, L w = F w (i.toTestFace.map q)) :
    ∃ R : G →L[ℝ] ScalarModes, ∀ w, synthesis 18 (R w) = tangentValue i e (F w) := by
  choose L hL using obs
  let T := fun q => (innerSL ℝ (fderiv ℝ i.toTestFace.map q e)).comp (L q)
  have eq (q) (w) : T q w = tangentValue i e (F w) q := by
    rw [tangentValue,← hL q w,real_inner_comm]
    rfl
  have hs : 4 ≤ (18:ℕ) := by norm_num
  have get (w : G) : ∃ y : ScalarModes, ∀ q, evaluate hs q y = T q w := by
    obtain ⟨O,op,sub,c⟩ := reg w
    have cf : ContDiff ℝ 19 (F w ∘ i.toTestFace.map) := by
      apply contDiff_iff_contDiffAt.mpr
      intro q
      exact (c.contDiffAt (op.mem_nhds (sub (inc (mem_range_self q))))).comp q
        i.ak.contDiff.contDiffAt
    have ct : ContDiff ℝ 19 (tangentValue i e (F w)) :=
      cf.inner ℝ (i.ak.fderiv.contDiff.clm_apply contDiff_const)
    obtain ⟨y,hy⟩ := synthesis_inversion hs ct.continuous tangentValue_periodic
      (load_summable_finite 18 (by norm_num; exact ct) tangentValue_periodic)
    exact ⟨y,fun q => (congrFun hy q).trans (eq q w).symm⟩
  obtain ⟨R,hR⟩ := Presented.observation T (evaluate hs) (fun x y h =>
    synthesis_injective hs (funext h)) get
  exact ⟨R,fun w => funext fun q => (hR w q).trans (eq q w)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
