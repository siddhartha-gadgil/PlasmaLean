/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSymmetricStep

/-! # Consequences of a uniform second difference bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}


/-- The auxiliary radius r may be chosen independently of the increment. -/
def SecondBound (F : ℝ × ℝ → ℝ) (D R : ℝ) : Prop :=
  ∀ (q v : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ R → ‖v‖ ≤ r →
    F (q+v) + F (q-v) - 2*F q ≤ D*r^2 + D*‖v‖^2/r

theorem second_bound (sol : ViscosityEikonal A F) (dom : Dominated A F)
    (cp : 0 < c) (Cp : 0 < C) (lo : ∀ z v, c*‖v‖ ≤ ‖A z v‖)
    (hi : ∀ z v, ‖A z v‖ ≤ C*‖v‖) (lip : ∀ x z, ‖A x - A z‖ ≤ C*‖x-z‖) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ SecondBound F D R := by
  let D := 14*C+2*(2*C^2/c)
  refine ⟨max D (C^2/c),c/(2*C),by unfold D; positivity,by positivity,?_⟩
  intro x v r pr small hv
  rw [le_div_iff₀ (by positivity),mul_comm] at small
  apply le_trans (symmetric_step sol dom cp Cp lo hi lip pr small hv x)
  apply add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  rw [show (C*‖v‖)^2/(c*r) = (C^2/c)*‖v‖^2/r by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) pr.le

variable {R : ℝ}

theorem SecondBound.scale (pd : 0 < D) (pr : 0 < R) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ × ℝ, 0 < ‖v‖ → ‖v‖ ≤ δ →
      ∃ r, 0 < r ∧ r ≤ R ∧ ‖v‖ ≤ r ∧ 9*(D*r^2 + D*‖v‖^2/r) ≤ ε*‖v‖ := by
  let K := 1+18*D/ε
  have pk : 0 < K := by unfold K; positivity
  refine ⟨min (R/K) (ε/(18*D*K^2)),by positivity,?_⟩
  intro v pv hv
  obtain ⟨a,b⟩ := le_min_iff.mp hv
  refine ⟨‖v‖*K,by positivity,(le_div_iff₀ pk).mp a,
    le_mul_of_one_le_right pv.le (by unfold K; exact le_add_of_nonneg_right (by positivity)),?_⟩
  have l := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp b) pv.le
  have u : 18*D*‖v‖^2/(‖v‖*K) ≤ ε*‖v‖ := by
    rw [div_le_iff₀ (by positivity)]
    have e : ε*K = ε+18*D := by unfold K; field_simp
    nlinarith [congrArg (fun x => x*‖v‖^2) e,mul_pos pe (sq_pos_of_pos pv)]
  rw [show 18*D*‖v‖^2/(‖v‖*K) = 18*(D*‖v‖^2/(‖v‖*K)) by ring] at u
  linarith

theorem SecondBound.contact (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (dg : DifferentiableAt ℝ G q) (eq : G q = F q) (below : ∀ᶠ x in 𝓝 q, G x ≤ F x) :
    HasFDerivAt F (fderiv ℝ G q) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε pe
  obtain ⟨δ,pδ,scale⟩ := SecondBound.scale pd pr (half_pos pe)
  have low : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), -(ε/2*‖v‖) ≤ F (q+v)-F q-fderiv ℝ G q v := by
    have t : Tendsto (fun v => q+v) (𝓝 (0 : ℝ × ℝ)) (𝓝 q) := by
      simpa using! (continuous_const (y := q) |>.add continuous_id).tendsto (0 : ℝ × ℝ)
    filter_upwards [t.eventually below,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp dg.hasFDerivAt).bound (half_pos pe)] with v a b
    simp only [Real.norm_eq_abs,abs_le] at b
    change G (q+v) ≤ F (q+v) at a
    linarith [b.1]
  have tn : Tendsto Neg.neg (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ × ℝ)
  filter_upwards [low,tn.eventually low,Metric.closedBall_mem_nhds (0 : ℝ × ℝ) pδ] with v l u hv
  simp only [norm_neg,map_neg,← sub_eq_add_neg] at u
  simp only [Real.norm_eq_abs,abs_le]
  rcases (norm_nonneg v).eq_or_lt with z|p
  · simp [norm_eq_zero.mp z.symm]
  obtain ⟨r,rp,s,b,e⟩ := scale v p (by simpa [Metric.mem_closedBall] using hv)
  constructor <;> linarith [h q v r rp s b,mul_pos pe p]

end PlasmaLean.Circular.Construction.Flow
