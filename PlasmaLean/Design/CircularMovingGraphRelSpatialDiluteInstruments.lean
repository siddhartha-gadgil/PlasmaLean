/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteHeat
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteGrid
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerimeter
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteProfiles

/-! # Read back the pulse on every dilated volume cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k L : ℝ} {W A O B E : Set Space} {U : ℝ → Set Space}

/-- Direct measurements at physical coordinates. The label resolution L
is specified in advance. The spatial grid itself dilates with the vessel. -/
structure Instruments (k L ε : ℝ) (s : SI.System W) (f : Signals)
    (ρ : ℝ → Space → ℝ) (g : Finset (Fin 3 → ℤ)) (U : ℝ → Set Space)
    (w : PulseHistory (k*10)) : Prop where
  profiles : Profiles k L s U w
  particles : ∀ r ∈ Ioc (0:ℝ) 1, Counts (cuts k U r) (signals k f) (w.volume r)
  heat : ∀ r ∈ Ioc (0:ℝ) 1, HeatAccount (cuts k U r) (signals k f) (w.volume r)
  thermal : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (k*10),
    (w.volume r).energy t = centered k (meter k s) g (cuts k U r) t
  electric : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, w.radialElectricField r t =
    Cuts.electric (cuts k U) ε (channel k k⁻¹ ρ) r t

theorem instruments {ε : ℝ} {s : SI.System W} {f : Signals} {ρ : ℝ → Space → ℝ}
    {g : Finset (Fin 3 → ℤ)} {h : PulseHistory 10}
    (p : 0 < k) (pk : 1 ≤ k) (pl : 0 < L) (n : Nested A O E B U)
    (pass : Passed n f s.meter g L (Cuts.electric U (ε/k) ρ) h) :
    Instruments k L ε s f ρ g U (history k h) := by
  have m {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : MeasurableSet (U r) :=
    (n.reg _ ⟨hr.1.le,hr.2⟩).op.measurableSet
  refine ⟨profiles p n pl pass.profile,fun _ hr => counts p pk (m hr) (pass.recorded.meter _ hr),
    fun _ hr => energy p pk (m hr) (pass.recorded.meter _ hr),?_,?_⟩
  · intro r hr t ht
    simp only [cuts,history,stored,centered_eq p (m hr) s f,pass.energy r hr _ (clock_time p ht)]
  intro r hr t
  have mr := (n.reg _ hr).op.measurableSet
  change h.radialElectricField r (t/k) / k = _
  rw [pass.electric_eq]
  exact (electric p mr ε ρ t).symm

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
