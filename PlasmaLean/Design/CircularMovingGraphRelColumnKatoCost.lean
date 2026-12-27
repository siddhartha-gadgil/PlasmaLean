/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoLeft

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

variable {R U A J B : ℝ} {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ}

theorem test_right (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (u : 0 < U) (wide : 2*U ≤ R)
    (cp : ContDiff ℝ 1 φ) (cm : ContDiff ℝ 1 ρ)
    (op : ∀ t ∈ Icc 0 T, ∀ z, B < |z| → φ (t,z) = 0)
    (sg : ∀ x, 0 ≤ φ x) (m : ∀ x, 0 ≤ ρ x)
    (c : Probe T K (tensor (cropped B φ) (capped U ρ)))
    (w : ContDiff ℝ 1 (Function.uncurry W))
    (g : ∀ t ∈ Icc 0 T, ∀ x : Y, ‖x.2‖ < R →
      |slice (Q i) t x - dt W t x - acting W (speciesFlow r i) t x| ≤ J) :
    (∫ t in Ioc 0 T, ∫ x, rhsRaw (tensor (cropped B φ) (capped U ρ))
      W (slice (Q i)) (speciesFlow r i) t x) ≤
      J * (∫ z, φ z ∂Planar.slab T) * ∫ p in ball (0:Space) R, ρ p := by
  have a := rhs_conf (confined_flow r i) (confined_source r src i) c w
  obtain ⟨f,h⟩ := reorder (R:=R) c.compact a
    (fun t x l => by simp [rhsRaw,c.off _ x l])
    (fun t x l => by simp [rhsRaw,tensor,capped_off u wide _ l])
  rw [← h]
  apply residual_cost f cp.continuous cm.continuous ⟨_,op⟩
  unfold Front.region
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Line.slab_interior T),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with y hy ny
  have b := cropped_le (B:=B) u wide sg m y.1.1 (y.1.2,y.2)
  rw [indicator_of_mem ny] at b
  rw [mul_comm J]
  exact mul_le_mul b (g _ (Ioo_subset_Icc_self hy) _ (mem_ball_zero_iff.mp ny))
    (abs_nonneg _) (mul_nonneg (sg _) (m _))

theorem test_start (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (u : 0 < U)
    (wide : 2*U ≤ R) (cp : ContDiff ℝ 1 φ) (cm : ContDiff ℝ 1 ρ)
    (op : ∀ z, B < |z| → φ (0,z) = 0) (sg : ∀ x, 0 ≤ φ x) (m : ∀ x, 0 ≤ ρ x)
    (c : Probe T K (tensor (cropped B φ) (capped U ρ)))
    (w : ContDiff ℝ 1 (Function.uncurry W))
    (g : ∀ x : Y, ‖x.2‖ < R → |seedProfile l r₀ Z i x - W 0 x| ≤ A) :
    (∫ x, tensor (cropped B φ) (capped U ρ) 0 x * |seedProfile l r₀ Z i x-W 0 x|) ≤
    A * (∫ z : ℝ, φ (0,z)) * ∫ p in ball (0:Space) R, ρ p := by
  have k := c.compact
  have a := ((seedProfile_local l r₀ Z i).integrableOn_isCompact k).sub
      ((slice_space w 0).continuous.continuousOn.integrableOn_compact k)
  apply start_cost _ cp.continuous cm.continuous ⟨_,op⟩
  · intro x
    by_cases y : x.2 ∈ ball (0:Space) R
    · rw [mul_comm A]
      have b := cropped_le (B:=B) u wide sg m 0 x
      exact mul_le_mul b (g _ (mem_ball_zero_iff.mp y)) (abs_nonneg _)
        (mul_nonneg (sg _) (indicator_nonneg (fun z _ => m z) _))
    simp [tensor,capped_off u wide _ y,indicator_of_notMem y]
  rw [← integrableOn_iff_integrable_of_support_subset (s:=K) (by
    intro x hx; exact by_contra fun l => hx (by simp [c.off _ x l]))]
  have y := (slice_space c.smooth 0).continuous
  obtain ⟨C,bc⟩ := k.exists_bound_of_continuousOn y.continuousOn
  exact a.abs.bdd_mul y.aestronglyMeasurable ((ae_restrict_mem k.measurableSet).mono bc)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
