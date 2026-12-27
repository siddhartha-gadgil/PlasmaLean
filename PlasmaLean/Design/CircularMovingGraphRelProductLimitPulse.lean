/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitRepresentative

/-! # The six-species velocity-averaging bridge for the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)
open Mild.Pulse (XP)
open MaxwellGroup

variable {K : Set Spacetime} {T L C : ℝ} {s : Sensors} {P : Parameters}
    {q m : Fin 6 → ℝ} {ρ M N Q R δ : ℕ → ℝ} {G : ℕ → ℝ → Mild.Cell → Mild.Cell}
    {a : ∀ n, Mild.Source q T (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {z : ℕ → ℕ}

/-- Obtain all observation hypotheses from actual pulse representatives
and the simultaneous six-species subsequence of velocity averaging.
A bound with the same coarse constant for all slots suffices in the limit. -/
theorem Observations.of_pulse
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (mk : MeasurableSet K) (sub : K ⊆ Mild.Pulse.slab T)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents T i (f n) (Function.uncurry (F i n)))
    (mg : ∀ i, Measurable (Function.uncurry (g i)))
    (coarse : ∀ i, ∀ᵐ y ∂(volume.restrict K).prod (Average.ν L), ‖g i y.1 y.2‖ ≤ C)
    (v : ∀ i, Mild.Pulse.Convergent K L (F i ∘ z) (g i)) :
    Observations (volume.restrict K) P s L C (fun i => F i ∘ z) g := by
  refine ⟨fun i n => mf i (z n),mg,?_,?_,coarse,fun i => (v i).1⟩
  · intro i n
    apply representative_ceiling (ri i (z n)) (mf i (z n)) _ mk sub L
    intro t d
    have b := ((r (z n)).evolution.box t d).mono
      ((add_le_add_right (mul_le_mul_of_nonneg_right d.2 (a (z n)).safe.growth) _).trans
        (box (z n)))
    filter_upwards [Measure.ae_ae_of_ae_prod b] with x y
    exact species_ae y i
  intro i e n
  apply representative_ceiling (ri i (z n)) (mf i (z n)) _ mk sub L
  intro t d
  filter_upwards [Measure.ae_ae_of_ae_prod ((r (z n)).fuel t d)] with x y
  filter_upwards [species_ae y i] with l m
  exact ⟨(m e).1,(m e).2.trans (fuel (z n))⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
