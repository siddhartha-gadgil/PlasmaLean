/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketProduct

/-! # Joint integrability of the packet gradient cost on each fixed tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}
variable {a : ℝ} {V : Fin 6 → ℝ → ℝ} {K : Set Space} {ψ : ℝ × Space → ℝ}

theorem gradientSlot_meas (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (j : 0 < a) (q : 0 < h)
    (B : ℝ) (c : Continuous ψ) (i : Fin 6) :
    Measurable (gradientSlot r f V B a h ψ i) := by
  have l : Measurable (fun z : Domain => (z.1,z.2.1 2,z.2.2)) := by fun_prop
  have g := (Variation.productGrad_meas (species_meas r i) (species_local r i)
    (mul_pos j q) q).measurable.norm.comp l
  have n := ((w i).cont p).measurable.comp proj.continuous.norm.measurable
  have s := Remove.location.continuous.measurable
  exact Measurable.ite
    (measurableSet_le proj.continuous.norm.measurable measurable_const)
    (((((c.measurable.comp s).mul n).mul measurable_const).mul
      ((gap_meas f).comp s)).mul g) measurable_const

theorem radius_charge {g : Domain → ℝ} {B : ℝ}
    (k : IsCompact K) (c : Measurable g)
    (u : ∀ᵐ z ∂region T K, ‖g z‖ ≤ C)
    (j : ∀ z, B < ‖z.2.2‖ → g z = 0) :
    Integrable g (region T K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 k.measure_ne_top
  have i : Integrable ((closedBall (0:Space) B).indicator fun _ => C) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ((i.comp_snd (volume.restrict K)).comp_snd (volume.restrict (Ioc 0 T))).mono'
    c.aestronglyMeasurable ?_
  filter_upwards [u] with z h
  by_cases y : z.2.2 ∈ closedBall (0:Space) B
  · rwa [indicator_of_mem y]
  · rw [indicator_of_notMem y,j z (by simpa [mem_closedBall] using y),norm_zero]

theorem gradientSlot_integrable (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (w : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (j : a ∈ Ioc (0:ℝ) 1)
    (q : h ∈ Ioc 0 ε) (_e1 : ε ≤ 1) (B : ℝ) (k : IsCompact K) (c : Continuous ψ)
    (i : Fin 6) : Integrable (gradientSlot r f V B a h ψ i) (region T K) := by
  obtain ⟨F,n,b⟩ := product_bound r (mul_pos j.1 q.1) q.1 i
  obtain ⟨U,u⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) T ×ˢ K) c.continuousOn
  let J := max 1 (ε^2)⁻¹
  have aJ : 0 ≤ J := le_trans zero_le_one (le_max_left _ _)
  have aF := f.pos
  refine radius_charge (B := 2*B) (C := |U| * J * ‖|charges e i|‖ * f.bound * F)
    k (gradientSlot_meas r f w p j.1 q.1 B c i) ?_ ?_
  · filter_upwards [ae_time T K,ae_space T k] with z t x
    unfold gradientSlot
    split
    · have h₁ := (u (Remove.location z) ⟨t,x⟩).trans (le_abs_self _)
      have h₂ : ‖gap f (Remove.location z)‖ ≤ f.bound := by
        rw [Real.norm_of_nonneg (show 0 ≤ gap f (Remove.location z) from f.nonneg _ _ _)]
        exact f.le _ _ _
      rw [norm_mul,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
      have h₃ := mul_le_mul h₁ (weight_upper w p i z.2.2) (norm_nonneg _) (abs_nonneg _)
      have h₄ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg (|charges e i|))
      exact mul_le_mul (mul_le_mul h₄ h₂ (norm_nonneg _) (by positivity))
        (b _ _) (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · intro z y
    simp [gradientSlot,y.not_ge]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
