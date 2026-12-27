/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainActual

/-! # Time-integrated bounds for the physical source variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {L T e M P₀ D Z : ℝ} {P : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    (r : Realization T e M P₀ D Z L d P angle H l r₀)
    {η ε : ℝ} {V : Fin 6 → ℝ → ℝ}

theorem source_time (src : SourceRep T L d P (linePhase r.b r.g) Q)
    (h : ∀ i, Variation.Weight ε (V i)) (p : 0 < η) (q : η ≤ ε) (j : ε ≤ 1) :
    Measurable (fun t => Variation.total η V (fun i => slice (Q i) t)) ∧
    IntegrableOn (fun t => Variation.total η V (fun i => slice (Q i) t)) (Ioc 0 T) := by
  obtain ⟨R,B,b⟩ := Direct.source_slots src
  have m := fun i => slice_meas (src.meas i)
  exact ⟨Variation.total_meas m h p q,Variation.total_time m
    (fun i => ae_of_all _ fun t => b t i) h p q j⟩

/-- Prefixes use the constants of the original interval. -/
theorem integrated (src : SourceRep T L d P (linePhase r.b r.g) Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε : ℝ} {V : Fin 6 → ℝ → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < η → η ≤ ε → ε ≤ 1 →
      ∀ S ∈ Icc (0:ℝ) T,
      (∫ t in Ioc 0 S, Variation.total η V (fun i => slice (Q i) t)) ≤
        K * (S + ∫ t in Ioc 0 S, Variation.variation r η V t) := by
  obtain ⟨K,k,g⟩ := realized r src
  refine ⟨K,k,?_⟩
  intro η ε V h p q j S s
  have a : Ioc (0:ℝ) S ⊆ Ioc 0 T := Ioc_subset_Ioc_right s.2
  have n := (source_time r src h p q j).2.mono_set a
  have m := (Variation.variation_time r h p q j).mono_set a
  have i : IntegrableOn (fun _ => (1:ℝ)) (Ioc 0 S) := integrableOn_const
  have e : S + (∫ t in Ioc 0 S, Variation.variation r η V t) =
      ∫ t in Ioc 0 S, 1 + Variation.variation r η V t := by
    rw [integral_add i m,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left s.1,
      smul_eq_mul,mul_one]
  rw [e,← integral_const_mul]
  apply integral_mono_ae n ((i.add m).const_mul K)
  filter_upwards [ae_mono (Measure.restrict_mono_set _ a) g] with t u using u h p q j

/-- The normalized pair indicator and the derivative kernel are both
admissible. No normalization of the replacement kernel is assumed. -/
theorem integrated_kernel (src : SourceRep T L d P (linePhase r.b r.g) Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε : ℝ} {V : Fin 6 → ℝ → ℝ} {J : Y → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < η → η ≤ ε → ε ≤ 1 →
      Variation.KernelAt η J → ∀ S ∈ Icc (0:ℝ) T,
      IntegrableOn (fun t => ∑ i, ∫ x, Variation.pair η (V i) (slice (Q i) t) J x)
        (Ioc 0 S) ∧
      (∫ t in Ioc 0 S, ∑ i, ∫ x, Variation.pair η (V i) (slice (Q i) t) J x) ≤
        K * (∫ s, J s) * (S + ∫ t in Ioc 0 S, Variation.variation r η V t) := by
  obtain ⟨K,k,d⟩ := integrated r src
  obtain ⟨R,B,b⟩ := Direct.source_slots src
  refine ⟨Variation.slope * K,mul_nonneg Variation.slope_pos.le k,?_⟩
  intro η ε V J h p q l j S s
  have m := (source_time r src h p q l).2.mono_set (Ioc_subset_Ioc_right s.2)
  have i : IntegrableOn (fun t => ∑ i, ∫ x, Variation.pair η (V i) (slice (Q i) t) J x)
      (Ioc 0 S) := integrable_finsetSum _ fun i _ =>
    (Variation.pair_time (T:=S) (slice_meas (src.meas i)) (ae_of_all _ fun t => b t i)
      (h i) p q l j).integral_prod_left
  refine ⟨i,?_⟩
  have y := mul_le_mul_of_nonneg_left (d h p q l S s)
    (mul_nonneg Variation.slope_pos.le (integral_nonneg (μ:=volume) j.nonneg))
  apply le_trans _ (y.trans_eq (by ring))
  rw [← integral_const_mul]
  exact integral_mono i (m.const_mul _) fun t => Variation.total_replace (b t) h p q l j

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
