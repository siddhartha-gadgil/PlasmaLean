/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateSlab

/-! # Visitor mass on a single time slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ b : ℝ} {R : Measure Book}

def seen (U : Set Space) (ℓ Δ b : ℝ) : Set Book :=
  {z | ∃ a ∈ Icc (z first).1 (z last).1 ∩ I,
    |a-b| ≤ Δ ∧ ℓ⁻¹ • particlePosition z a ∈ U}

theorem seen_bound (f : Bounds m C) (u : Width k i C P ℓ t r Δ)
    (c : Smooth k) (a : Aligned k y ℓ) (e : ∀ s, frequency y i s = t / ‖s.2.2‖^3)
    (d : Cuts.Regular D) (h : Kinetic.Process D y i R) (g : U ⊆ k.sheet)
    (j : ∀ᵐ z ∂R, Cap k ℓ z P)
    (p : ∀ᵐ s ∂Kinetic.incoming D y i 0 10, s ∈ zoneCap k ℓ P)
    (w : ∀ᵐ s ∂Kinetic.occupied D y i 0 10, s ∈ zoneCap k ℓ P) (b : ℝ) :
    R.real (seen U ℓ Δ b) ≤
      (Kinetic.incoming D y i 0 10).real (slab (shell k ℓ r) Δ b) +
      (Kinetic.occupied D y i 0 10).real (slab (shell k ℓ r) Δ b) * (2/Δ) := by
  have := incoming_finite d y i 0 10
  have := occupied_finite d y i 0 10
  have l := delay_mem r Δ b (sensor_mem m ℓ i t y c (one_pos.trans_le u.rate))
  have a₀ := u.positive
  refine le_trans (Maximal.localized d h l (by positivity : 0 < r^2) ?_) (add_le_add ?_ ?_)
  · filter_upwards [h.histories,j] with z q v
    rintro ⟨s,m₀,n,o⟩
    have k' : (travel z s).1 = s := by
      rw [q.2.2.2.2.2.2.2 s m₀.2,min_eq_left m₀.1.2,max_eq_right m₀.1.1]
    refine ⟨s,m₀,on_time (b:=b) (z:=(travel z s).1) u.duration.1 ?_
      (at_mark (s:=travel z s) f u (g o) (v s m₀.1 (g o).1))⟩
    rwa [k']
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [p] with s z
    exact fun k => (located f u z k).1
  · have q := slab_meas (Δ:=Δ) (b:=b) (shell_meas k ℓ r)
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator q]
    refine integral_mono_ae (Maximal.cost_integrable d l _) ((integrable_const _).indicator q) ?_
    exact w.mono fun s z => cost f u c a (e s) z

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
