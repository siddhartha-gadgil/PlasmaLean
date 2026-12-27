/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateStrip

/-! # A momentum derivative integrated across moving step discontinuities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

variable {K : Set (ℝ × Y)} {L ρ δ : ℝ}

private theorem supported_integral {G : Y → ℝ} (m : Measurable G)
    (p : 0 < ρ) (q : 0 < δ)
    (h : ∀ᵐ u, |G u| ≤
      (closedBall (0:ℝ) ρ ×ˢ closedBall (0:Space) δ).indicator (fun _ => L) u) :
    Integrable G ∧ |∫ u, G u| ≤ (2*ρ*(δ^3*volume.real (ball (0:Space) 1))) * L := by
  let B := closedBall (0:ℝ) ρ ×ˢ closedBall (0:Space) δ
  have k : IsCompact B := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
  have i : Integrable (B.indicator (fun _ => L)) :=
    (integrableOn_const k.measure_lt_top.ne).integrable_indicator k.measurableSet
  have j := i.mono' m.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨j,abs_integral_le_integral_abs.trans
    ((integral_mono_ae j.abs i h).trans_eq ?_)⟩
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  rw [integral_indicator k.measurableSet,setIntegral_const,smul_eq_mul]
  change ((volume : Measure ℝ).prod (volume : Measure Space)).real
    (closedBall 0 ρ ×ˢ closedBall 0 δ) * L = _
  rw [measureReal_prod_prod,Real.volume_real_closedBall p.le,
    Measure.addHaar_real_closedBall _ _ q.le,dim]

/-- The coefficient may include a phase multiplier. Only its norm on
the support of the mollifier enters this estimate. -/
theorem step_pointwise {B : ℝ} (b : 0 < B)
    (h : ∀ δ η : ℝ, 0 < δ → 0 < η → ∀ u v : Y,
      |fderiv ℝ (rectangle δ η) u v| ≤
        B / (δ * η^4) * ‖v.2‖ + B / (δ^2 * η^3) * ‖v.1‖)
    (p : 0 < ρ) (q : 0 < δ)
    {V : Y → Space} {g : Y → ℝ} (mv : Measurable V) (mg : Measurable g)
    (l : ∀ᵐ u : Y, ‖u.1‖ ≤ ρ → ‖u.2‖ ≤ δ → ‖V u‖ * |g u| ≤ L) :
    Integrable (fun u => fderiv ℝ (rectangle ρ δ) u (0,V u) * g u) ∧
    |∫ u, fderiv ℝ (rectangle ρ δ) u (0,V u) * g u| ≤
      (2 * volume.real (ball (0:Space) 1) * B / δ) * L := by
  have c : Continuous (fun z : Y × Y => fderiv ℝ (rectangle ρ δ) z.1 z.2) :=
    (((rectangle_smooth ..).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_snd
  have m : Measurable (fun u => fderiv ℝ (rectangle ρ δ) u (0,V u) * g u) :=
    (c.measurable.comp (measurable_id.prodMk (measurable_const.prodMk mv))).mul mg
  have r := supported_integral (L:=B/(ρ*δ^4)*L) m p q
  have d : (2 * ρ * (δ ^ 3 * volume.real (ball (0:Space) 1))) * (B/(ρ*δ^4)*L) =
      2 * volume.real (ball (0:Space) 1) * B / δ * L := by field_simp
  rw [← d]
  apply r
  filter_upwards [l] with u hu
  by_cases w : u ∈ closedBall (0:ℝ) ρ ×ˢ closedBall (0:Space) δ
  · have g₁ := hu (mem_closedBall_zero_iff.mp w.1) (mem_closedBall_zero_iff.mp w.2)
    have g₂ := h ρ δ p q u (0,V u)
    simp only [norm_zero,mul_zero,add_zero] at g₂
    rw [indicator_of_mem w,abs_mul]
    refine (mul_le_mul_of_nonneg_right g₂ (abs_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left g₁ (by positivity)
  have n := fderiv_of_notMem_tsupport ℝ (mt (fun h => rectangle_tsupport p q h) w)
  simp [n,indicator_of_notMem w]

/-- The discontinuous part has spacetime L¹ cost at most C times the
aspect ratio. The constant is independent of both positive scales. -/
theorem step_bound (k : IsCompact K) (pl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a δ : ℝ, 0 < a → 0 < δ →
      ∀ (V : ℝ × Y → Y → Space) (g : ℝ × Y → Y → ℝ),
      Measurable (Function.uncurry V) → Measurable (Function.uncurry g) →
      (∀ᵐ z ∂volume.restrict K, ∀ᵐ u : Y, ‖u.1‖ ≤ a*δ → ‖u.2‖ ≤ δ →
        ‖V z u‖ * |g z u| ≤ L * front (a*δ) z) →
      let D := fun z u => fderiv ℝ (rectangle (a*δ) δ) u (0,V z u) * g z u
      (∀ᵐ z ∂volume.restrict K, Integrable (D z)) ∧
      IntegrableOn (fun z => |∫ u, D z u|) K ∧
      (∫ z in K, |∫ u, D z u|) ≤ C*a := by
  obtain ⟨B,b,h⟩ := rectangle_deriv_bound
  obtain ⟨A,p,j⟩ := front_estimate k
  let W := 2 * volume.real (ball (0:Space) 1) * B
  have w : 0 ≤ W := by unfold W; positivity
  refine ⟨W*L*A,by positivity,?_⟩
  intro a δ pa pd V g mv mg l D
  have term : ∀ᵐ z ∂volume.restrict K, Integrable (D z) ∧
      |∫ u, D z u| ≤ W/δ * (L * front (a*δ) z) := by
    filter_upwards [l] with z hz
    exact step_pointwise b h (mul_pos pa pd) pd
      (mv.comp (measurable_const.prodMk measurable_id))
      (mg.comp (measurable_const.prodMk measurable_id)) hz
  have c : Continuous (fun u : Y × Y => fderiv ℝ (rectangle (a*δ) δ) u.1 u.2) :=
    (((rectangle_smooth ..).continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      continuous_snd
  have md : Measurable (Function.uncurry D) :=
    (c.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk mv))).mul mg
  have mi : Measurable (fun z => |∫ u, D z u|) := by
    simp only [← Real.norm_eq_abs]
    exact md.stronglyMeasurable.integral_prod_right.measurable.norm
  have s := ((front_integrable (a*δ) k).const_mul L).const_mul (W/δ)
  have r : IntegrableOn (fun z => |∫ u, D z u|) K :=
    s.mono' mi.aestronglyMeasurable (term.mono fun z u => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact u.2)
  refine ⟨term.mono fun _ u => u.1,r,(integral_mono_ae r s (term.mono fun _ u => u.2)).trans ?_⟩
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (j _ (mul_pos pa pd).le) pl) (div_nonneg w pd.le)).trans_eq ?_
  field_simp

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
