/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketGradient

/-! # Reaction cost at the dyadic scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T C L ε : ℝ} {m ν : Fin 6 → Domain → ℝ}
    {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ} {K : Set Space} {V : Fin 6 → ℝ → ℝ}

def reactSlot (m : Fin 6 → Domain → ℝ) (V : Fin 6 → ℝ → ℝ)
    (ψ : ℝ × Space → ℝ) (i : Fin 6) (z : Domain) :=
  ψ (Remove.location z) * V i ‖z.2.2‖ * m i z

theorem reactSlot_int (w : Discrepancy T L C m)
    (b : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε) (k : IsCompact K)
    {ψ : ℝ × Space → ℝ} (u : Continuous ψ) (i : Fin 6) :
    Integrable (reactSlot m V ψ i) (region T K) := by
  obtain ⟨U,h⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) T ×ˢ K) u.continuousOn
  suffices Integrable (reactSlot (phase T m) V ψ i) (region T K) by
    refine this.congr ?_
    filter_upwards [region_time T K] with z hz
    rw [reactSlot,reactSlot,phase_eq m i z hz]
  have b₁ := ((b i).cont p).measurable.comp proj.continuous.norm.measurable
  have b₂ := u.measurable.comp Remove.location.continuous.measurable
  refine radius_charge (C := |U| * max 1 (ε^2)⁻¹ * C) (B := L) k
    ((b₂.mul b₁).mul (w.measurable_phase i)) ?_ ?_
  · filter_upwards [ae_time T K,ae_space T k] with z t x
    have h₁ := (h (Remove.location z) ⟨t,x⟩).trans (le_abs_self _)
    have h₂ := mul_le_mul h₁ (weight_upper b p i z.2.2) (norm_nonneg _) (abs_nonneg _)
    rw [reactSlot,norm_mul,norm_mul,Real.norm_of_nonneg (w.box i z).1]
    exact mul_le_mul h₂ (w.box i z).2 (w.box i z).1 (by positivity)
  · intro z y
    exact mul_eq_zero_of_right _ (by_contra fun h => y.not_ge (w.occupied h).2.2)

def reactionRow (u : Cone.Box) (θ : ℝ → ℝ) (t : ℝ) := 2 * θ t * u.mass t

theorem reactionRow_int {u : Cone.Box} (w : u.Wedge T) (a : TimeTest T θ ξ) :
    IntegrableOn (reactionRow u θ) (Icc 0 T) :=
  IntegrableOn.continuousOn_mul (continuous_const.mul a.smooth.continuous).continuousOn
    (u.mass_integrable w) isCompact_Icc

theorem reaction_bound (w : Discrepancy T L C m) (v : Weight ν)
    (b : ∀ i, Variation.Weight ε (V i)) (p : 0 < ε)
    (rate : ∀ i z, V i ‖z.2.2‖ ≤ 2 * ν i z) (k : IsCompact K)
    (a : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (s : Cone.TangentTest χ) :
    reaction T K V m (tube θ ρ χ) ≤ ∫ t in Icc 0 T, reactionRow (boxOf w v) θ t := by
  have i := reactSlot_int w b p k (tube_smooth a c s).continuous
  change (∑ j, ∫ z, reactSlot m V (tube θ ρ χ) j z ∂region T K) ≤ _
  simp_rw [← fun j => iterated_eq (i j)]
  refine row_bound i (reactionRow_int (wedge w v) a) ?_
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc 0 T := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h₁,(boxOf w v).wedge_bound (wedge w v)] with t ht u y
  have l : 0 ≤ 2 * θ t := mul_nonneg (by norm_num) (a.nonneg t)
  refine (integral_mono_ae (rows_integrable y)
    (((horizontal u.1).1.const_mul (2*θ t)).integrableOn (s := K)) ?_).trans ?_
  · filter_upwards [row_fibers y] with x hx
    have h₂ (j : Fin 6) :
        (∫ p, reactSlot m V (tube θ ρ χ) j (t,x,p)) ≤
          (2*θ t * Cone.beta (lateral x)) * ∫ p, weighted T m ν j (t,x,p) := by
      rw [← integral_const_mul]
      refine integral_mono (hx j) ((w.fiber v j t x).const_mul _) fun y => ?_
      have m₁ := mul_le_mul_of_nonneg_left (rate j (t,x,y)) (tube_nonneg a c s (t,x))
      have m₂ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (spatial_bound c s x).2 (a.nonneg t))
        (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (v.nonneg j (t,x,y)))
      rw [reactSlot,weighted,phase_eq m j (t,x,y) ht]
      exact (mul_le_mul_of_nonneg_right (m₁.trans m₂)
        (w.bound j (t,x,y) ht).1).trans_eq (by ring)
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => h₂ j).trans_eq ?_
    rw [← Finset.mul_sum,transverse,← mul_assoc]
    change _ = _ * (boxOf w v).val t (x 2) (lateral x)
    rw [val_eq]
    rfl
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (transverse_bound u.1 K) l

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
