/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAngleTestRadius

/-! # Angular test convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff RealInnerProductSpace

variable {f : Space → ℝ} {ν h : ℝ}
def axis (g : ℝ → ℝ) (ν h : ℝ) := difference g (angularStep ν h) / (6*h)
def operator (f : Space → ℝ) (x : Space) (ν h : ℝ) :=
  ((∑ k : Turn, f (Bath.turn (angularStep ν h) k x))/6 - f x)/h
def lap (f : Space → ℝ) (x : Space) :=
  ∑ i, deriv (deriv (curve f i x)) 0

theorem axes (f : Space → ℝ) (x : Space) (ν h : ℝ) :
    operator f x ν h = ∑ i, axis (curve f i x) ν h := by
  have neg (i : Fin 3) (s : ℝ) : Bath.turn s (i,false) x = orbit i x (-s) := by
    fin_cases i <;> simp [orbit,Bath.turn]
  have z (i : Fin 3) : curve f i x 0 = f x := by
    unfold curve
    rw [Function.comp_apply,show orbit i x 0 = x by
      ext j; fin_cases i <;> fin_cases j <;> simp [orbit,Bath.turn]]
  unfold operator axis difference
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,neg,z,Fin.sum_univ_three]
  unfold curve orbit
  simp only [Function.comp_apply]
  ring

theorem pair {g : ℝ → ℝ} (c : ContDiff ℝ 2 g) (_pn : 0 ≤ ν) (_ph : 0 < h) :
    ∃ s t : ℝ, |s| ≤ angularStep ν h ∧ |t| ≤ angularStep ν h ∧
      axis g ν h = (angularStep ν h)^2/(6*h) *
        ((deriv (deriv g) s + deriv (deriv g) t)/2) := by
  let a := angularStep ν h
  have p : 0 ≤ a := le_min zero_le_one (sqrt_nonneg _)
  rcases p.eq_or_lt with eq|pos
  · refine ⟨0,0,by simpa using p,by simpa using p,?_⟩
    unfold axis difference
    rw [show angularStep ν h = 0 from eq.symm]
    ring_nf
  obtain ⟨s,hs,m⟩ := taylor c pos.ne'
  obtain ⟨t,ht,n⟩ := taylor c (neg_lt_zero.mpr pos).ne
  rw [uIoo_of_lt pos] at hs
  rw [uIoo_comm,uIoo_of_lt (neg_lt_zero.mpr pos)] at ht
  refine ⟨s,t,abs_le.mpr ⟨by change -a ≤ _; linarith [hs.1],hs.2.le⟩,
    abs_le.mpr ⟨ht.1.le,ht.2.le.trans p⟩,?_⟩
  change (g a+g (-a)-2*g 0)/(6*h) = a^2/(6*h)*_
  rw [div_mul_eq_mul_div]
  congr 1
  linarith

theorem smooth (c : ContDiff ℝ 2 f) (i x) : ContDiff ℝ 2 (curve f i x) :=
  c.comp ((smooth_fixed i x).of_le (by simp))

theorem bounded (c : ContDiff ℝ 2 f) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, ‖x‖ ≤ P → ∀ ν h : ℝ, 0 ≤ ν → 0 < h →
      |operator f x ν h| ≤ C * ν * ‖x‖ := by
  choose C b d using fun i => linear_bound c i P
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun _ _ => b _),fun x hx ν h pn ph => ?_⟩
  rw [axes,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨s,t,u,v,e⟩ := pair (smooth c i x) pn ph
  have l : angularStep ν h ≤ 1 := min_le_left _ _
  have k : (angularStep ν h)^2/(6*h) ≤ ν := by
    rw [div_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (le_min zero_le_one (sqrt_nonneg _))
      (min_le_right _ _) 2).trans ?_
    rw [sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ angularStep ν h ^2/(6*h) by positivity),
    mul_comm (C i),mul_assoc]
  apply mul_le_mul k _ (abs_nonneg _) pn
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith [d i x hx s (u.trans l),d i x hx t (v.trans l)])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.AngleTest
