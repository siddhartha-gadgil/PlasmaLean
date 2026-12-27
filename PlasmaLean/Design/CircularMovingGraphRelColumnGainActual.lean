/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainTotal
public import PlasmaLean.Design.CircularMovingGraphRelColumnBirth
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionActual

/-! # The uniform physical source bound for the realized planar column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {C L : ℝ} {P : Parameters}

theorem birth_bound (d : Calibrated) (P : Parameters) (C L : ℝ) (c : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε R B : ℝ} {V : Fin 6 → ℝ → ℝ}
      {F J : Fin 6 → Y → ℝ} {U : ℝ → Cell},
      (∀ i, Variation.Weight ε (V i)) → 0 < η → η ≤ ε → ε ≤ 1 →
      Direct.Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      (∀ i, Variation.Slot R B (J i)) →
      (∀ i, ∀ᵐ z, ∀ᵐ x, J i (z,x) = Direct.birth d P i (U z) x) →
      Variation.total η V J ≤ K * (1+Variation.total η V F) := by
  obtain ⟨K,k,g⟩ := total_bound c (gated d P L c)
  refine ⟨K,k,?_⟩
  intro η ε R B V F J U m p q l f u j e
  apply g m p q l f u j
  intro i
  filter_upwards [u,e i] with z a y
  filter_upwards [y,actual d i a] with x r s using r.trans s

variable {T e M P₀ D Z : ℝ} {d : Calibrated} {angle : Fin 6 → ℝ → ℝ}
    {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    (r : Realization T e M P₀ D Z L d P angle H l r₀)

/-- N-473 (7) for the actual controlled reaction and transfer law. A
single time-null set works for all scales and all choices of the six
weights, including constant weights on any zero-rate species. -/
theorem realized (src : SourceRep T L d P (linePhase r.b r.g) Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ {η ε : ℝ} {V : Fin 6 → ℝ → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < η → η ≤ ε → ε ≤ 1 →
      Variation.total η V (fun i => slice (Q i) t) ≤ K * (1+Variation.variation r η V t) := by
  obtain ⟨A,a,b⟩ := Direct.realized r src 215000
  obtain ⟨D',d',h⟩ := birth_bound d P r.C L ((norm_nonneg _).trans (species_bound r 0 0 0))
  obtain ⟨_,_,j⟩ := Direct.realized_birth r
  refine ⟨A+D',add_nonneg a d',?_⟩
  filter_upwards [b,j,Measure.ae_ae_of_ae_prod r.solution.bounds.packed] with t s e u
  intro η ε V m p q l
  obtain ⟨J,k,v⟩ := e
  rw [add_mul]
  exact (s m p q l k v).trans (add_le_add le_rfl
    (h m p q l (Direct.data r.solution.bounds.phase t L) u k v))

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
