/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionFull
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateJoint

/-! # Application to the traces of the realized column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
open Change.Variation

variable {C L T : ℝ} {P : Parameters} {d : Calibrated}
    {g Q : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem data (a : Kinetic.PhaseBox C g) (t L : ℝ) :
    Data L C (fun z => cellsOf L g (t,z)) (fun i => slice (density L g i) t) := by
  refine ⟨fun i => ⟨(slice_meas (density_meas a i L)).of_uncurry_left,
    fun y => density_bound a i L _ _,?_⟩,ae_of_all _ fun z i => density_slot a i L (t,z)⟩
  intro y h
  exact indicator_of_notMem (show y.2 ∉ closedBall (0:Space) L by
    rwa [mem_closedBall_zero_iff,not_le]) _

theorem source_slots (a : SourceRep T L d P g Q) :
    ∃ R B : ℝ, ∀ t i, Slot R B (slice (Q i) t) := by
  obtain ⟨R,_,s⟩ := a.support
  obtain ⟨B,_,b⟩ := a.bound
  refine ⟨R,B,fun t i => ⟨(slice_meas (a.meas i)).of_uncurry_left,fun _ => b _ _ _,?_⟩⟩
  intro y h
  exact s i (t,y.1) y.2 (by rwa [mem_closedBall_zero_iff,not_le])

variable {e M P₀ D Z : ℝ} {angle : Fin 6 → ℝ → ℝ}
    {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P₀ D Z L d P angle H l r₀)

/-- A single constant controls all admissible widths and weight choices,
outside a common time-null set. The only remaining cost is the chart birth. -/
theorem realized (src : SourceRep T L d P (linePhase r.b r.g) Q) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ {η ε B : ℝ} {v : Fin 6 → ℝ → ℝ} {J : Fin 6 → Y → ℝ},
      (∀ j, Variation.Weight ε (v j)) → 0 < η → η ≤ ε → ε ≤ 1 →
      (∀ i, Slot R B (J i)) →
      (∀ i, ∀ᵐ z, ∀ᵐ x, J i (z,x) = birth d P i
        (cellsOf L (linePhase r.b r.g) (t,z)) x) →
      Variation.total η v (fun i => slice (Q i) t) ≤
        K * (1 + Variation.total η v (fun i => speciesPhase r i t)) + Variation.total η v J := by
  obtain ⟨D',B',b⟩ := source_slots src
  obtain ⟨K,k,u⟩ := full_bound d P r.C L D' R
    ((norm_nonneg _).trans (species_bound r 0 0 0))
  refine ⟨K,k,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod r.solution.bounds.packed,
    Measure.ae_ae_of_ae_prod src.eq] with t m n
  intro η ε B v J h p q j g e
  exact u h p q j (data r.solution.bounds.phase t L) m (b t) g
    (fun i => n.mono fun _ y => y i) e

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
