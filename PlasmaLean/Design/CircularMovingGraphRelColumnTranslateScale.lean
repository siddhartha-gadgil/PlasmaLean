/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateKernel

/-! # Bounds on the differentiated product mollifier at fixed aspect ratio -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance


variable {a δ η : ℝ}

/-- The two derivatives are kept separate, so a jump in the momentum
component does not cost a derivative on the shorter normal scale. -/
theorem rectangle_deriv (δ η : ℝ) (u v : Y) :
    fderiv ℝ (rectangle δ η) u v =
      bump δ u.1 * fderiv ℝ (bump η) u.2 v.2 +
      bump η u.2 * fderiv ℝ (bump δ) u.1 v.1 := by
  have p := ((bump_smooth (X:=ℝ) δ).differentiable (by simp) u.1).hasFDerivAt.comp u
    hasFDerivAt_fst
  have q := ((bump_smooth (X:=Space) η).differentiable (by simp) u.2).hasFDerivAt.comp u
    hasFDerivAt_snd
  exact DFunLike.congr_fun (p.mul q).fderiv v

theorem rectangle_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ η : ℝ, 0 < δ → 0 < η → ∀ u v : Y,
      |fderiv ℝ (rectangle δ η) u v| ≤
        C / (δ * η^4) * ‖v.2‖ + C / (δ^2 * η^3) * ‖v.1‖ := by
  obtain ⟨c,pc,hc⟩ := bump_bounds (X:=ℝ)
  obtain ⟨d,pd,hd⟩ := bump_bounds (X:=Space)
  refine ⟨c*d,mul_pos pc pd,fun δ η p q u v => ?_⟩
  have x := hc _ p u.1
  have y := hd _ q u.2
  simp only [Module.finrank_self,pow_one,Space,finrank_euclideanSpace_fin] at x y
  rw [rectangle_deriv]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (bump_nonneg p _),← Real.norm_eq_abs]
    refine (mul_le_mul x.1 ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right y.2 (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · rw [abs_mul,abs_of_nonneg (bump_nonneg q _),← Real.norm_eq_abs]
    refine (mul_le_mul y.1 ((ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right x.2 (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem fixed_bound (pa : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > 0, ∀ u v : Y,
      |fderiv ℝ (rectangle (a*δ) δ) u v| ≤ C / δ^5 * ‖v‖ := by
  obtain ⟨B,b,h⟩ := rectangle_deriv_bound
  refine ⟨B/a+B/a^2,by positivity,fun δ p u v => ?_⟩
  apply (h _ _ (mul_pos pa p) p u v).trans
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity : 0 ≤ B / (a*δ*δ^4)))
    (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity : 0 ≤ B / ((a*δ)^2*δ^3)))).trans_eq ?_
  field_simp

theorem rectangle_tsupport (p : 0 < δ) (q : 0 < η) :
    tsupport (rectangle δ η) ⊆ closedBall (0:ℝ) δ ×ˢ closedBall (0:Space) η := by
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro u hu
  exact ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
    hu (rectangle_off p q (Or.inl h.le))),mem_closedBall_zero_iff.mpr (le_of_not_gt fun h =>
      hu (rectangle_off p q (Or.inr h.le)))⟩

theorem rectangle_deriv_off (pa : 0 < a) (ha : a ≤ 1) (p : 0 < δ) {u : Y}
    (h : δ < ‖u‖) : fderiv ℝ (rectangle (a*δ) δ) u = 0 := by
  apply fderiv_of_notMem_tsupport
  intro hu
  obtain ⟨x,y⟩ := rectangle_tsupport (mul_pos pa p) p hu
  exact h.not_ge (max_le ((mem_closedBall_zero_iff.mp x).trans
    (mul_le_of_le_one_left p.le ha)) (mem_closedBall_zero_iff.mp y))

/-- A common positive envelope for Lipschitz increments times the
differentiated kernel. Its total mass is independent of δ. -/
def envelope (C δ : ℝ) : Y → ℝ :=
  (closedBall (0:Y) δ).indicator (fun _ => C / δ^4)

theorem envelope_shrinks {C : ℝ} (pc : 0 ≤ C) :
    Shrinking (envelope C) (C * volume.real (ball (0:Y) 1)) := by
  refine ⟨mul_nonneg pc measureReal_nonneg,fun _ _ =>
    measurable_const.indicator measurableSet_closedBall,fun _ _ =>
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall,?_,?_,?_⟩
  · exact fun _ _ => indicator_nonneg (fun _ _ => by positivity)
  · exact fun _ _ u hu => indicator_of_notMem (mt mem_closedBall_zero_iff.mp hu.not_ge) _
  · intro δ p
    have dim : Module.finrank ℝ Y = 4 := by simp [Y,Space,Module.finrank_prod]
    rw [envelope,integral_indicator measurableSet_closedBall,setIntegral_const,
      smul_eq_mul,Measure.addHaar_real_closedBall _ _ p.le,dim]
    exact le_of_eq (by field_simp)

theorem rectangle_shrinks (pa : 0 < a) (ha : a ≤ 1) :
    Shrinking (fun δ => rectangle (a*δ) δ) 1 := by
  refine ⟨zero_le_one,fun _ _ => (rectangle_smooth ..).continuous.measurable,
    fun _ p => rectangle_integrable (mul_pos pa p) p,
    fun _ p => rectangle_nonneg (mul_pos pa p) p,?_,
    fun _ p => (rectangle_integral (mul_pos pa p) p).le⟩
  intro δ p u hu
  apply rectangle_off (mul_pos pa p) p
  rcases le_max_iff.mp hu.le with h | h
  · exact Or.inl ((mul_le_of_le_one_left p.le ha).trans h)
  exact Or.inr h

theorem differential_envelope (pa : 0 < a) (ha : a ≤ 1) {L : ℝ} (l : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0, ∀ u v : Y, (‖u‖ ≤ δ → ‖v‖ ≤ L * ‖u‖) →
      |fderiv ℝ (rectangle (a*δ) δ) u v| ≤ envelope C δ u := by
  obtain ⟨B,b,h⟩ := fixed_bound pa
  refine ⟨B*L,mul_nonneg b.le l,fun δ p u v hv => ?_⟩
  rcases le_or_gt ‖u‖ δ with d|d
  · rw [envelope,indicator_of_mem (mem_closedBall_zero_iff.mpr d)]
    refine (h δ p u v).trans ((mul_le_mul_of_nonneg_left
      ((hv d).trans (mul_le_mul_of_nonneg_left d l)) (by positivity)).trans_eq ?_)
    field_simp
  rw [rectangle_deriv_off pa ha p d]
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact (envelope_shrinks (mul_nonneg b.le l)).nonneg δ p u

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
