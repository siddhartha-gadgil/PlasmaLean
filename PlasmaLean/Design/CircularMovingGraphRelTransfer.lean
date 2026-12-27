/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildSource
public import PlasmaLean.Design.CircularMovingGraphRelReactionActivation

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal

structure Block where
  src : Fin 6
  dst : Fin 6
  χ : Space → ℝ
  h : Space → ℝ
  meas : Measurable χ
  target : Measurable h
  W : ℝ
  H : ℝ
  hp : 0 ≤ H
  input : ∀ x, χ x ∈ Icc 0 1
  output : ∀ x, h x ∈ Icc 0 H
  cut : ∀ x ∉ closedBall 0 W, χ x = 0
  reach : ∀ x ∉ closedBall 0 W, h x = 0
  unit : (∫ x, h x) = 1
  M : ℝ
  mp : 0 ≤ M

namespace Block
variable (a : Block) {p : ℝ≥0∞}

def mask := place a.src a.χ
def birth := place a.dst a.h

theorem mask_range (y : Flight.Species.Momentum) : a.mask y ∈ Icc 0 1 := by
  unfold mask place
  split
  · exact a.input _
  exact ⟨le_rfl,zero_le_one⟩

theorem birth_range (y : Flight.Species.Momentum) : a.birth y ∈ Icc 0 a.H := by
  unfold birth place
  split
  · exact a.output _
  exact ⟨le_rfl,a.hp⟩

def window := (univ : Set (Fin 6)) ×ˢ closedBall (0:Space) a.W

theorem compact : IsCompact a.window := isCompact_univ.prod (isCompact_closedBall _ _)

theorem bounded_mem (p : ℝ≥0∞) {f : Flight.Species.Momentum → ℝ} (m : Measurable f)
    {C : ℝ} (h : ∀ y, ‖f y‖ ≤ C) (off : ∀ y ∉ a.window, f y = 0) : MemLp f p μ := by
  have : IsFiniteMeasure (μ.restrict a.window) :=
    isFiniteMeasure_restrict.mpr a.compact.measure_lt_top.ne
  have b : MemLp (a.window.indicator fun _ => C) p μ :=
    (memLp_indicator_iff_restrict a.compact.measurableSet.nullMeasurableSet).mpr (memLp_const _)
  apply b.mono' m.aestronglyMeasurable
  filter_upwards with y
  by_cases e : y ∈ a.window
  · rw [indicator_of_mem e]; exact h y
  simp [e,off _ e]

theorem birth_mem (p : ℝ≥0∞) : MemLp a.birth p μ := by
  refine a.bounded_mem _ (place_meas a.target _) (C:=a.H) (fun y => ?_) ?_
  · rw [Real.norm_of_nonneg (a.birth_range y).1]
    exact (a.birth_range y).2
  intro y hy
  simp [birth,place,a.reach y.2 (fun h => hy ⟨mem_univ _,h⟩)]

def take (u : Fiber p) (y : Flight.Species.Momentum) := a.mask y * clip a.M u y

theorem take_le (u : Fiber p) (y : Flight.Species.Momentum) : ‖a.take u y‖ ≤ ‖clip a.M u y‖ := by
  rw [take,norm_mul,Real.norm_of_nonneg (a.mask_range y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (a.mask_range y).2

theorem take_mem (u : Fiber p) : MemLp (a.take u) p μ :=
  (Lp.memLp (clip a.M u)).norm.mono' ((place_meas a.meas _).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _)) (Eventually.of_forall (a.take_le u))

def loss (u : Fiber p) : Fiber p := (a.take_mem u).toLp _
def profile (p : ℝ≥0∞) : Fiber p := (a.birth_mem p).toLp _

theorem loss_eq (u : Fiber p) : ⇑(a.loss u) =ᵐ[μ] a.take u := (a.take_mem u).coeFn_toLp
theorem profile_eq (p : ℝ≥0∞) : ⇑(a.profile p) =ᵐ[μ] a.birth := (a.birth_mem p).coeFn_toLp

theorem take_off (u : Fiber p) (y : Flight.Species.Momentum) (e : y ∉ a.window) :
    a.take u y = 0 := by
  simp [take,mask,place,a.cut y.2 (fun h => e ⟨mem_univ _,h⟩)]

theorem take_int (u : Fiber p) : Integrable (a.take u) μ := by
  have b : MemLp (a.window.indicator fun _ => a.M) 1 μ := by
    have : IsFiniteMeasure (μ.restrict a.window) :=
      isFiniteMeasure_restrict.mpr a.compact.measure_lt_top.ne
    exact (memLp_indicator_iff_restrict a.compact.measurableSet.nullMeasurableSet).mpr (memLp_const _)
  refine memLp_one_iff_integrable.mp (b.mono' (a.take_mem u).aestronglyMeasurable ?_)
  filter_upwards [clip_box a.mp u] with y h
  by_cases e : y ∈ a.window
  · rw [indicator_of_mem e]
    exact (a.take_le u y).trans ((Real.norm_of_nonneg h.1).le.trans h.2)
  simp [e,a.take_off _ _ e]

variable [Fact (1 ≤ p)]

theorem loss_lip : LipschitzWith 1 (a.loss (p:=p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  refine le_trans ?_ ((clip_lip a.M).dist_le_mul u v)
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (a.loss u) (a.loss v),Lp.coeFn_sub (clip a.M u) (clip a.M v),
    a.loss_eq u,a.loss_eq v] with y e f g h
  rw [e,f,Pi.sub_apply,Pi.sub_apply,g,h,take,take,← mul_sub,norm_mul,
    Real.norm_of_nonneg (a.mask_range y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (a.mask_range y).2
def count (u : Fiber p) := ∫ y, a.take u y ∂μ

omit [Fact (1 ≤ p)] in
theorem count_eq (u : Fiber p) : a.count u = ∫ y in a.window, a.loss u y ∂μ := by
  rw [← integral_indicator a.compact.measurableSet,count]
  apply integral_congr_ae
  filter_upwards [a.loss_eq u] with y e
  by_cases h : y ∈ a.window
  · rw [indicator_of_mem h,e]
  rw [indicator_of_notMem h,a.take_off _ _ h]


theorem count_lip (hp : p = 1 ∨ p = 2) :
    ∃ C : ℝ≥0, LipschitzWith C (a.count (p:=p)) := by
  rcases hp with rfl|rfl
  · refine ⟨1,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
    refine le_trans ?_ (a.loss_lip.dist_le_mul u v)
    rw [dist_eq_norm,dist_eq_norm,L1.norm_eq_integral_norm,count,count,
      ← integral_sub (a.take_int u) (a.take_int v)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (a.loss u) (a.loss v),a.loss_eq u,a.loss_eq v] with y e h j
    simp only [e,Pi.sub_apply,h,j]
  let w := indicatorConstLp 2 a.compact.measurableSet
    (a.compact.measure_lt_top (μ:=μ)).ne (1:ℝ)
  have e (u : Fiber 2) : a.count u = inner ℝ w (a.loss u) := by
    rw [count_eq,L2.inner_indicatorConstLp_eq_inner_setIntegral]
    simp
  refine ⟨‖w‖₊,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  rw [dist_eq_norm,e,e,← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa [dist_eq_norm] using a.loss_lip.dist_le_mul u v

theorem loss_size :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Fiber p, ‖a.loss u‖ ≤ C := by
  let w := indicatorConstLp p a.compact.measurableSet (a.compact.measure_lt_top (μ:=μ)).ne a.M
  refine ⟨‖w‖,norm_nonneg _,fun u => Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [a.loss_eq u,clip_box a.mp u,
    (show ⇑w =ᵐ[μ] a.window.indicator (fun _ => a.M) from indicatorConstLp_coeFn)]
    with y e h j
  rw [e,j]
  by_cases k : y ∈ a.window
  · rw [indicator_of_mem k,Real.norm_of_nonneg a.mp]
    exact (a.take_le u y).trans ((Real.norm_of_nonneg h.1).le.trans h.2)
  rw [a.take_off _ _ k,indicator_of_notMem k]
