/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRegion
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Lower semicontinuity of cell distances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
theorem cell_dual (u : Cell) {a : ℝ} (h : a < ‖u‖) :
    ∃ φ : Species.Momentum → ℝ, Continuous φ ∧ (∀ y, ‖φ y‖ ≤ 1) ∧ a < integralTest φ u := by
  let ε := (‖u‖-a)/4
  have pe : 0 < ε := by unfold ε; linarith
  obtain ⟨v,_,b,c,i⟩ := (L1.integrable_coeFn u).exists_hasCompactSupport_integral_sub_le pe
  let r (n : ℕ) : ℝ := 1 / (n+1)
  let d (n : ℕ) (y : Species.Momentum) := v y / max |v y| (r n)
  have pos (n : ℕ) (y) : 0 < max |v y| (r n) := by unfold r; positivity
  have dc (n) : Continuous (d n) := c.div (c.abs.max continuous_const) (fun y => (pos n y).ne')
  have bd (n y) : ‖d n y‖ ≤ 1 := by
    rw [Real.norm_eq_abs,show d n y = _ from rfl,abs_div,abs_of_pos (pos n y)]
    exact (div_le_one (pos n y)).mpr (le_max_left _ _)
  have l : Tendsto (fun n => ∫ y, v y * d n y ∂Species.μ) atTop
      (𝓝 (∫ y, ‖v y‖ ∂Species.μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖v y‖)
      (fun n => (c.mul (dc n)).aestronglyMeasurable) i.norm
    · intro n
      filter_upwards with y
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bd n y)
    filter_upwards with y
    by_cases e : v y = 0
    · simp [e]
    have tr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_const_nhds.congr'
    filter_upwards [tr.eventually (gt_mem_nhds (abs_pos.mpr e))] with n hn
    change ‖v y‖ = v y * (v y / max |v y| (r n))
    rw [max_eq_left hn.le,Real.norm_eq_abs,← mul_div_assoc,← sq,← sq_abs,sq,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr e)]
  obtain ⟨n,hn⟩ := (l.eventually (lt_mem_nhds (sub_lt_self _ pe))).exists
  refine ⟨d n,dc n,bd n,?_⟩
  have j := (L1.integrable_coeFn u).sub i
  have w := (L1.integrable_coeFn u).mul_bdd (dc n).aestronglyMeasurable
    (ae_of_all _ (bd n))
  have j₁ := integral_mono (L1.integrable_coeFn u).norm (j.norm.add i.norm)
    (fun y => norm_le_norm_sub_add (u y) (v y))
  have j₂ := integral_mono (i.mul_bdd (dc n).aestronglyMeasurable (ae_of_all _ (bd n)))
    (j.norm.add w) (fun y => by
      change v y * d n y ≤ ‖u y - v y‖ + u y * d n y
      have yb := mul_le_of_le_one_right (norm_nonneg (v y - u y)) (bd n y)
      rw [← norm_mul,norm_sub_rev] at yb
      linarith [le_trans (le_abs_self _) yb,sub_mul (v y) (u y) (d n y)])
  simp only [Pi.add_apply] at j₁ j₂
  rw [integral_add j.norm i.norm] at j₁
  rw [integral_add j.norm w] at j₂
  unfold integralTest
  unfold ε at b hn
  rw [L1.norm_eq_integral_norm] at h b hn
  simp only [Pi.sub_apply] at j₁ j₂
  linarith

variable {s : Sensors} {P : Parameters} {v : ℕ → Cell} {u : Cell}

theorem cell_lower (h : CellLimit P s L v u) (U : Cell) {a : ℝ} (ha : a < ‖u-U‖) :
    ∀ᶠ n in atTop, a < ‖v n-U‖ := by
  obtain ⟨φ,c,b,t⟩ := cell_dual _ ha
  have i (w : Cell) := (L1.integrable_coeFn w).mul_bdd c.aestronglyMeasurable (ae_of_all _ b)
  have eq (w : Cell) : integralTest φ (w-U) = integralTest φ w - integralTest φ U := by
    unfold integralTest
    rw [← integral_sub (i w) (i U)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub w U] with y hy
    rw [hy,Pi.sub_apply,sub_mul]
  rw [eq] at t
  have lim := h.whole (φ:=φ) (fun i => c.comp (continuous_const.prodMk continuous_id))
  unfold Reading at lim
  filter_upwards [(lim.sub_const (integralTest φ U)).eventually (lt_mem_nhds t)] with n hn
  rw [← eq] at hn
  refine hn.trans_le ?_
  rw [L1.norm_eq_integral_norm]
  apply integral_mono (i _) (L1.integrable_coeFn _).norm
  intro y
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (b y)

theorem cell_min (h : CellLimit P s L v u) (U : Cell) :
    Tendsto (fun n => min ‖v n-U‖ ‖u-U‖) atTop (𝓝 ‖u-U‖) :=
  tendsto_order.mpr ⟨fun _ ha => (cell_lower h U ha).mono fun _ hn => lt_min hn ha,
    fun _ ha => Eventually.of_forall fun _ => (min_le_right _ _).trans_lt ha⟩

theorem cell_ceiling (h : StoppedCell P s L u) :
    ‖u‖ ≤ Species.μ.real (allSlots L) * (s.v.M * 1) := by
  have j := integralTest_bound (φ:=fun _ => 1) (C:=1) h.box h.support (by simp)
  refine le_trans (le_of_eq ?_) j
  rw [Real.norm_eq_abs,integralTest,← show ‖u‖ = ∫ x, u x * 1 ∂Species.μ by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [h.box] with y hy
    rw [Real.norm_of_nonneg hy.1,mul_one],abs_of_nonneg (norm_nonneg _)]

variable {V : ℝ × Space → Cell} {U : ℝ → Cell} {ψ : ℝ × Space → ℝ}

theorem tube_cost (me : AEStronglyMeasurable V (tube A b))
    (st : ∀ᵐ x ∂tube A b, StoppedCell P s L (V x))
    (cu : Continuous U) (c : Continuous ψ) :
    Integrable (fun x => ‖V x - U x.1‖ * ψ x) (tube A b) := by
  have k := (isCompact_Icc (a:=(0:ℝ)) (b:=A)).prod (isCompact_closedBall (0:Space) b)
  obtain ⟨D,d⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=A)).exists_bound_of_continuousOn cu.continuousOn
  have i : Integrable ψ (tube A b) := by
    rw [tube,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (c.continuousOn.integrableOn_compact k).mono_set
      (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  apply Integrable.bdd_mul (c:=Species.μ.real (allSlots L) * (s.v.M * 1) + D) i
    (me.sub (cu.comp continuous_fst).aestronglyMeasurable).norm
  have j : ∀ᵐ x ∂tube A b, x.1 ∈ Ioc 0 A :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [j,st] with x hx e
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add (cell_ceiling e) (d _ (Ioc_subset_Icc_self hx)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
