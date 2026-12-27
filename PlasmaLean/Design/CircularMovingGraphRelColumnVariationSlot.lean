/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationTotal
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionLimit

/-! # Variation of the realized planar phase densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

open MaxwellGroup Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Planar
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {η ε : ℝ} {V : Fin 6 → ℝ → ℝ}

private theorem measured_at {G : ℝ → Y → ℝ} (m : Measurable (Function.uncurry G))
    (s : ℝ) : Measurable (G s) :=
  m.comp (show Measurable (fun y : Y => (s,y)) from measurable_const.prodMk measurable_id)

theorem species_slot (i : Fin 6) (t : ℝ) :
    Slot L r.C (speciesPhase r i t) := by
  refine ⟨measured_at (species_meas r i) t,
    species_bound r i t,fun y hy => ?_⟩
  unfold speciesPhase slice density
  rw [indicator_of_notMem (show y.2 ∉ closedBall (0:Space) L from
    mt mem_closedBall_zero_iff.mp hy.not_ge)]

def variation (η : ℝ) (V : Fin 6 → ℝ → ℝ) (t : ℝ) :=
  total η V (fun i => speciesPhase r i t)

theorem variation_nonneg (h : ∀ i, Weight ε (V i)) (p : 0 < η) (t : ℝ) :
    0 ≤ variation r η V t :=
  total_nonneg h p _

theorem variation_meas (h : ∀ i, Weight ε (V i)) (p : 0 < η) (q : η ≤ ε) :
    Measurable (variation r η V) := total_meas (species_meas r) h p q

variable (h : ∀ i, Weight ε (V i)) (p : 0 < η) (q : η ≤ ε) (b : ε ≤ 1)
include h p q b

theorem variation_time :
    IntegrableOn (variation r η V) (Ioc 0 T) :=
  total_time (species_meas r) (fun i => ae_of_all _ (species_slot r i)) h p q b

theorem variation_bound (t : ℝ) :
    variation r η V t ≤ 6 * (mass L * (r.C + r.C) / η) :=
  total_bound (fun i => species_slot r i t) h p q b

theorem variation_directional (t : ℝ) {s : Y} (d : ‖s‖ ≤ η) :
    (∑ i, modulus (base (V i)) (speciesPhase r i t) s) ≤ slope * η * variation r η V t :=
  total_directional (fun i => species_slot r i t) h p q b d

theorem variation_ball (t : ℝ) :
    (∑ i, ∫ x, pair η (V i) (speciesPhase r i t) (ballKernel η) x) ≤
      slope * volume.real (ball (0:Y) 1) * variation r η V t :=
  total_ball (fun i => species_slot r i t) h p q b

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
