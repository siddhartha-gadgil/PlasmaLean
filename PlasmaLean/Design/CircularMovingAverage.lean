/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingReal

/-! # Real twist bounds on a moving sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set

open Real MeasureTheory

private def turnMean (f : ℝ → ℂ) := (2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t

private theorem turn_lower {f : ℝ → ℂ} {m : ℝ} (cf : Continuous f)
    (lo : ∀ t : ℝ, m ≤ (f t).re) : m ≤ (turnMean f).re := by
  have pos : (0:ℝ) < 2*π := by positivity
  have bound := intervalIntegral.integral_mono_on (μ := volume) pos.le
    (continuous_const.intervalIntegrable _ _) ((Complex.continuous_re.comp cf).intervalIntegrable _ _) (fun t _ => lo t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at bound
  change m ≤ Complex.reCLM ((2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t)
  rw [map_smul, ← Complex.reCLM.intervalIntegral_comp_comm (cf.intervalIntegrable _ _),
    smul_eq_mul, le_inv_mul_iff₀ pos]
  exact bound

theorem mean_trace_lower {m : ℝ} {f : Angular}
    (cf : Continuous (fun p : ℝ × ℝ => f (p.1,p.2)))
    (lo : ∀ x y : ℝ, m ≤ (f (x,y)).re) : m ≤ (mean f).re := by
  have eq : mean f = turnMean (fun y => turnMean (fun x => f (x,y))) := by
    simp [mean,coeff2,row,coeff1,turnMean,Complex.real_smul]
  rw [eq]
  apply turn_lower
  · unfold turnMean
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun y x : ℝ => f (x,y))
      (cf.comp continuous_swap) 0 (2*π)).const_smul ((2*π)⁻¹)
  · intro y
    exact turn_lower (cf.comp (continuous_id.prodMk continuous_const)) (fun x => lo x y)

theorem mean_trace_upper {M : ℝ} {f : Angular}
    (cf : Continuous (fun p : ℝ × ℝ => f (p.1,p.2)))
    (hi : ∀ x y : ℝ, (f (x,y)).re ≤ M) : (mean f).re ≤ M := by
  have h := mean_trace_lower (m := -M) (f := fun z => -1*f z)
    (continuous_const.mul cf) (fun x y => by simpa using hi x y)
  rw [mean_mul] at h
  simpa using h

namespace MetricSheet
open MetricData.RealBounds

variable {t m M β δ B : ℝ} (S : MetricSheet t m M β)

theorem twist_real (z : ℝ × ℝ)
    (hd : 0 < S.g.disc t z (fderiv ℝ S.F z (1,0))) :
    S.twistCoef (embedPoint z) = (S.g.Q t z (fderiv ℝ S.F z (1,0)) : ℂ) := by
  obtain ⟨a,b,c,e⟩ := S.ext z
  unfold twistCoef rootAt
  rw [S.lift.first,S.f.restrict_root S.ext _ _ _ hd]
  simp [ComplexMetric.det,a,b,c,e,MetricData.Q,MetricData.det,MetricData.level]

theorem average (b : S.g.RealBounds S.F δ B) (pd : 0 < δ) (pb : 0 < B)
    (ht : t ∈ Icc (0:ℝ) 1) (hr : S.r ≤ δ) :
    ∃ Q : ℝ, mean S.twistCoef = (Q:ℂ) ∧ lower δ B ≤ Q ∧ Q ≤ upper B S.r ∧
      Continuous (fun p : ℝ × ℝ => S.twistCoef (p.1,p.2)) := by
  let P := fun z => fderiv ℝ S.F z (1,0)
  have cp : Continuous P :=
    ((S.aff.an.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have safe (z) : (z,P z) ∈ S.g.safe t S.r := by
    change S.r^2 ≤ S.g.disc t z (P z)
    apply (pow_le_pow_left₀ S.pos.le hr 2).trans
    apply (b.margin z).trans
    unfold MetricData.disc MetricData.level P
    linarith [mul_nonneg (b.pos z).le ht.1]
  have hd (z) : 0 < S.g.disc t z (P z) := (sq_pos_of_pos S.pos).trans_le (safe z)
  have e (x y : ℝ) : S.twistCoef (x,y) = (S.g.Q t (x,y) (P (x,y)) : ℂ) :=
    S.twist_real (x,y) (hd _)
  have cont : Continuous (fun p : ℝ × ℝ => S.twistCoef (p.1,p.2)) := by
    simp_rw [e]
    have cd : Continuous S.g.det := (b.ca.mul b.cc).sub (b.cb.pow 2)
    have cl : Continuous (S.g.level t) := b.ce.add continuous_const
    have cr : Continuous (fun z => S.g.root t z (P z)) :=
      ((b.cc.mul cl).sub (cd.mul (cp.pow 2))).sqrt
    exact Complex.continuous_ofReal.comp ((cd.mul cl).div (cr.pow 3)
      fun z => pow_ne_zero _ (Real.sqrt_pos.mpr (hd z)).ne')
  have est (z) := (b.bounds pd pb ht).range S.pos (by positivity) (by positivity) (safe z)
  refine ⟨(mean S.twistCoef).re,Complex.ext rfl ?_,mean_trace_lower cont ?_,
    mean_trace_upper cont ?_,cont⟩
  · exact mean_real fun x y => by rw [e,Complex.ofReal_im]
  · intro x y
    rw [e,Complex.ofReal_re]
    exact (est (x,y)).1
  · intro x y
    rw [e,Complex.ofReal_re]
    exact (est (x,y)).2

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
