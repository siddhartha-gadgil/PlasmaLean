/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSnapshot

/-! # An explicit modulus for translation of local field-phase profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}

local instance : (volume : Measure (ℝ × Space)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

def shiftCost (V : Atlas) (Z : ℝ × Space → ℝ) (y : Space) (z : ℝ × Space) :=
  2 * (Z z + Z (z+(0,y)) + ‖V (z+(0,y))-V z‖)

theorem shift_meas (m : StronglyMeasurable V) (n : Measurable Z) (y : Space) :
    Measurable (shiftCost V Z y) := by
  have b : Measurable (fun z : ℝ × Space => z+(0,y)) := measurable_id.add_const _
  exact measurable_const.mul ((n.add (n.comp b)).add ((m.comp_measurable b).sub m).norm.measurable)

theorem shift_pos (p : ∀ z, 0 ≤ Z z) (V : Atlas) (y : Space) (z : ℝ × Space) :
    0 ≤ shiftCost V Z y z := by
  unfold shiftCost
  exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (p _) (p _)) (norm_nonneg _))

theorem shift_integral (m : Integrable V) (n : Integrable Z) (y : Space) :
    Integrable (shiftCost V Z y) ∧
    (∫ z, shiftCost V Z y z) = 2 * ((∫ z, Z z) + (∫ z, Z z) + ∫ z, ‖V (z+(0,y))-V z‖) := by
  have g := measurePreserving_add_right (volume : Measure (ℝ × Space)) (0,y)
  have a := g.integrable_comp_of_integrable n
  have b := g.integrable_comp_of_integrable m
  refine ⟨((n.add a).add (b.sub m).norm).const_mul _,?_⟩
  unfold shiftCost
  rw [integral_const_mul]
  simp only [Function.comp_def] at a b
  erw [integral_add (n.add a) (b.sub m).norm,integral_add n a,integral_add_right_eq_self]
  rfl

theorem uniform_translation (m : Integrable V) {η : ℝ} (p : 0 < η) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ y ∈ ball (0:Space) r, ∀ {Z : ℝ × Space → ℝ},
    Integrable Z → (∫ z, Z z) ≤ η/8 → (∫ z, shiftCost V Z y z) ≤ η := by
  have e : Tendsto (fun y : Space => -((0:ℝ),y)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun y : Space => -((0:ℝ),y)) := by fun_prop
    simpa only [show ((0:ℝ),(0:Space)) = 0 from rfl,neg_zero] using h.tendsto 0
  have h := m.tendsto_integral_norm_translate_sub e
  simp only [sub_neg_eq_add,sub_zero] at h
  obtain ⟨r,pr,k⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.eventually (gt_mem_nhds (show 0 < η/4 by positivity)))
  refine ⟨min r 1,⟨lt_min pr zero_lt_one,min_le_right _ _⟩,?_⟩
  intro y hy Z i b
  rw [(shift_integral m i y).2]
  linarith only [k y (ball_subset_ball (min_le_left r 1) hy),b]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
