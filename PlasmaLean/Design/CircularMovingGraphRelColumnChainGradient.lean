/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnChain
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainKernel

/-! # Uniform weighted gradient estimate after momentum smoothing -/
@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

open MaxwellGroup Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Planar
open scoped NNReal
open Change.Gain

variable {L M η ε : ℝ} {v : ℝ → ℝ} {F : Y → ℝ}

def momentumGrad (η : ℝ) (F : Y → ℝ) (y : Y) :=
  fderiv ℝ (Change.Gain.smear η (fun x => F (y.1,x))) y.2

theorem Slot.fuel (a : Slot L M F) (n : ∀ y, 0 ≤ F y) (z : ℝ) :
    ∃ B, Fuel M B (fun x => F (z,x)) := by
  have c : Measurable (fun x => F (z,x)) :=
    a.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨_,⟨⟨c,ae_of_all _ fun _ => n _,?_⟩,ae_of_all _ fun _ => a.bound _,le_rfl⟩⟩
  have i : Integrable ((closedBall (0:Space) L).indicator (fun _ => M)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  apply i.mono' c.aestronglyMeasurable
  filter_upwards with x
  by_cases h : x ∈ closedBall (0:Space) L
  · rw [indicator_of_mem h]
    exact a.bound _
  rw [indicator_of_notMem h,a.off (z,x) (lt_of_not_ge fun j =>
    h (mem_closedBall_zero_iff.mpr j)),norm_zero]

theorem Slot.grad_meas (a : Slot L M F) (n : ∀ y, 0 ≤ F y) (p : 0 < η) :
    StronglyMeasurable (momentumGrad η F) := by
  let f (y : Y) (x : Space) := (F (y.1,x) - F y) • fderiv ℝ (bump η) (y.2-x)
  have m : Measurable (Function.uncurry f) := by
    have := a.meas
    have := ((bump_smooth η (X:=Space)).continuous_fderiv (by simp)).measurable
    unfold Function.uncurry f
    fun_prop
  refine Eq.mp (congrArg StronglyMeasurable ?_) (m.stronglyMeasurable.integral_prod_right' (ν:=volume))
  funext y
  obtain ⟨_,b⟩ := a.fuel n y.1
  exact (b.smear_derivative p y.2).symm

def defect (η : ℝ) (v : ℝ → ℝ) (F : Y → ℝ) (y : Y) (x : Space) :=
  base v y * difference η (fun p => F (y.1,p)) y.2 x

theorem defect_int (a : Slot L M F) (h : Weight ε v)
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) {D : ℝ}
    (w : ∀ x : Space, ‖x‖ ≤ η → modulus (base v) F (0,-x) ≤ D*η) :
    Integrable (Function.uncurry (defect η v F)) ((volume : Measure Y).prod volume) ∧
    (∫ y, ∫ x, defect η v F y x) ≤ (∫ x, Change.Gain.cost η x) * (D*η) := by
  have m : Measurable (Function.uncurry (defect η v F)) := by
    have := a.meas
    have := (h.base_cont (p.trans_le q)).measurable
    have := (cost_cont η).measurable
    unfold Function.uncurry defect difference
    fun_prop
  have n (y : Y) (x : Space) : 0 ≤ defect η v F y x :=
    mul_nonneg (h.base_nonneg _) (diff_nonneg p _ _ _)
  have e (y : Y) (x : Space) : defect η v F y x =
      Change.Gain.cost η x * (base v y * |F (y+(0,-x))-F y|) := by
    cases y; simp [defect,difference,Real.norm_eq_abs,sub_eq_add_neg,mul_left_comm]
  have i (x : Space) : Integrable (fun y => defect η v F y x) := by
    simp_rw [e]
    rcases le_or_gt ‖x‖ η with d|d
    · exact ((a.shift_int h (p.trans_le q) (s:=(0,-x))
        (by simpa [Prod.norm_def] using d.trans (q.trans l))).1).const_mul _
    simp [cost_off p _ d]
  have b (x : Space) : (∫ y, defect η v F y x) ≤ Change.Gain.cost η x * (D*η) := by
    simp_rw [e,integral_const_mul]
    rcases le_or_gt ‖x‖ η with d|d
    · exact mul_le_mul_of_nonneg_left (w x d) (cost_nonneg p _)
    simp [cost_off p _ d]
  have j : Integrable (Function.uncurry (defect η v F)) ((volume : Measure Y).prod volume) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ i,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (n _ _)]
    apply ((cost_int p).mul_const (D*η)).mono'
      (m.stronglyMeasurable.integral_prod_left' (μ:=volume)).aestronglyMeasurable
    filter_upwards with x
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg fun y => n y x)]
    exact b x
  refine ⟨j,?_⟩
  rw [integral_integral_swap j,← integral_mul_const]
  exact integral_mono j.integral_prod_right ((cost_int p).mul_const _) b

theorem weighted_grad (a : Slot L M F) (n : ∀ y, 0 ≤ F y) (h : Weight ε v)
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) {D : ℝ}
    (w : ∀ x : Space, ‖x‖ ≤ η → modulus (base v) F (0,-x) ≤ D*η) :
    Integrable (fun y => base v y * ‖momentumGrad η F y‖) ∧
    (∫ y, base v y * ‖momentumGrad η F y‖) ≤ (∫ x, Change.Gain.cost η x) * D := by
  obtain ⟨g,b⟩ := defect_int a h p q l w
  have m := (h.base_cont (p.trans_le q)).aestronglyMeasurable.mul
    (a.grad_meas n p).norm.aestronglyMeasurable (μ:=volume)
  have bound : ∀ᵐ y : Y, base v y * ‖momentumGrad η F y‖ ≤
      (∫ x, defect η v F y x)/η := by
    filter_upwards [g.prod_right_ae] with y hy
    rw [le_div_iff₀ p]
    have j := h.base_nonneg y
    rcases j.eq_or_lt with t|t
    · simp [defect,← t]
    obtain ⟨_,u⟩ := a.fuel n y.1
    have e : Integrable (difference η (fun z => F (y.1,z)) y.2) := by
      have v := hy.const_mul (base v y)⁻¹
      simp only [Function.uncurry_apply_pair,defect,← mul_assoc,
        inv_mul_cancel₀ t.ne',one_mul] at v
      exact v
    unfold defect
    rw [integral_const_mul,mul_assoc,mul_comm _ η]
    exact mul_le_mul_of_nonneg_left (u.smear_cost p _ e).2 j
  have i := g.integral_prod_left.div_const η
  constructor
  · apply i.mono' m
    filter_upwards [bound] with y e
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (h.base_nonneg _) (norm_nonneg _))]
    exact e
  refine (integral_mono_of_nonneg (ae_of_all _ fun y =>
    mul_nonneg (h.base_nonneg _) (norm_nonneg _)) i bound).trans ?_
  rw [integral_div,div_le_iff₀ p,mul_assoc]
  exact b

variable {T e P D Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : Fin 6 → ℝ → ℝ}

def gradCost (V : Fin 6 → ℝ → ℝ) (t η : ℝ) (i : Fin 6) (y : Y) :=
  base (V i) y * ‖momentumGrad η (speciesPhase r i t) y‖

theorem grad_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε B : ℝ} {V : Fin 6 → ℝ → ℝ} {t : ℝ},
      (∀ i, Weight ε (V i)) → ε ≤ 1 → 0 ≤ B →
      (∀ s : Y, ‖s‖ ≤ ε → translated r V t s ≤ B * ‖s‖) →
      ∀ η ∈ Ioc 0 ε, (∀ i, Integrable (gradCost r V t η i)) ∧
        (∑ i, ∫ y, gradCost r V t η i y) ≤ C * B := by
  obtain ⟨J,j,z⟩ := Change.Gain.cost_mass
  refine ⟨6*J,by positivity,?_⟩
  intro ε B V t h l b tr η a
  have n (i : Fin 6) (y : Y) : 0 ≤ speciesPhase r i t y :=
    indicator_nonneg (fun x _ => ((r.solution.bounds.phase i).2 _ x).1) _
  have w (i : Fin 6) (x : Space) (hx : ‖x‖ ≤ η) :
      modulus (base (V i)) (speciesPhase r i t) (0,-x) ≤ B*η := by
    have g : ‖((0:ℝ),-x)‖ ≤ η := by simpa [Prod.norm_def] using hx
    apply le_trans _ ((tr _ (g.trans a.2)).trans (mul_le_mul_of_nonneg_left g b))
    unfold translated
    exact Finset.single_le_sum (f:=fun k => modulus (base (V k)) (speciesPhase r k t) (0,-x))
      (fun k _ => integral_nonneg fun y => mul_nonneg ((h k).base_nonneg _) (abs_nonneg _))
      (Finset.mem_univ _)
  have u (i : Fin 6) := weighted_grad (species_slot r i t) (n i) (h i) a.1 a.2 l (w i)
  refine ⟨fun i => (u i).1,?_⟩
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (u i).2.trans (mul_le_mul_of_nonneg_right (z _ a.1) b))) ?_
  simp [mul_assoc]

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
