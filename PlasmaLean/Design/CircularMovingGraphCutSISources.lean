/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIGrid

/-! # Local energy and number balances from bounded sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


/-- Bounded field data on the time interval. -/
structure BoundedField (f : ℝ → Space → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bound : ∃ M : ℝ, ∀ t ∈ I, ∀ x, ‖f t x‖ ≤ M

namespace BoundedField
variable {f g : ℝ → Space → ℝ} {E : Set Space}

theorem slice (m : BoundedField f) (fin : volume E ≠ ⊤) {t} (h : t ∈ I) :
    IntegrableOn (f t) E := by
  obtain ⟨M,b⟩ := m.bound
  exact IntegrableOn.of_bound fin.lt_top
    (m.meas.comp ((measurable_const (a := t)).prodMk measurable_id)).aestronglyMeasurable
    M (ae_of_all _ (b t h))

theorem timed (m : BoundedField f) (fin : volume E ≠ ⊤) : Spacetime E f := by
  obtain ⟨M,b⟩ := m.bound
  refine IntegrableOn.of_bound ?_ m.meas.aestronglyMeasurable M ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top fin.lt_top
  filter_upwards [ae_mono (Measure.restrict_mono
    (show I ×ˢ E ⊆ I ×ˢ (univ : Set Space) from prod_mono Subset.rfl (subset_univ _)) le_rfl)
    (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ))] with x hx
  exact b x.1 hx.1 x.2

theorem sub (a : BoundedField f) (b : BoundedField g) : BoundedField (f-g) := by
  obtain ⟨M,c⟩ := a.bound
  obtain ⟨N,d⟩ := b.bound
  exact ⟨a.meas.sub b.meas, M+N,fun t h x => (norm_sub_le _ _).trans
    (add_le_add (c t h x) (d t h x))⟩

theorem add (a : BoundedField f) (b : BoundedField g) : BoundedField (f+g) := by
  obtain ⟨M,c⟩ := a.bound
  obtain ⟨N,d⟩ := b.bound
  exact ⟨a.meas.add b.meas, M+N,fun t h x => (norm_add_le _ _).trans
    (add_le_add (c t h x) (d t h x))⟩

theorem of_major {R : ℝ} {f : PhaseMoment.Field ℝ} (m : Major R f) :
    BoundedField (PhaseMoment.mean R f) := by
  obtain ⟨M,b⟩ := m.uniform
  exact ⟨m.meas_mean,M,fun t _ => b t⟩

end BoundedField

namespace System
variable {A O W E : Set Space} (s : System W) (p : Powers)

theorem bounded_work : BoundedField (s.signals p).work := by
  have b (i : Fin 4) : BoundedField (s.work i) := by
    have a := BoundedField.of_major ((s.u i).forces (smooth i))
    rw [s.tested_energy i] at a
    have d := a.sub (BoundedField.of_major (s.gains i))
    change BoundedField (s.born i+s.work i-s.born i) at d
    rwa [add_sub_cancel_left] at d
  change BoundedField (∑ i, s.work i)
  rw [Fin.sum_univ_four]
  exact (((b _).add (b _)).add (b _)).add (b _)

/-- Local reaction assumptions only. The mechanical balances and the work
bounds are derived by momentum and space integration. -/
structure Sources : Prop extends s.Moments p where
  nuclear : BoundedField p.release
  heat : BoundedField p.alpha
  lightLoss : BoundedField p.rad
  other : BoundedField p.sink
  positive : ∀ t ∈ I, ∀ x, 0 ≤ p.release t x ∧ 0 ≤ p.alpha t x ∧ 0 ≤ p.rad t x

def Launch (A O E : Set Space) : Prop :=
  ∀ i, (s.u (position i)).number 0 =ᵐ[volume.restrict E]
    O.indicator (nominal A (launchShare i) (launchShare i))

theorem local_laws (mw : MeasurableSet W) (fin : volume E ≠ ⊤) (m : s.Sources p)
    (init : s.Launch A O E) : ∃ M, Laws A O E W M (s.signals p) := by
  obtain ⟨M,h,n⟩ := s.balances p mw m.toMoments
  exact ⟨M,h,n,⟨fun _ => m.nuclear.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).1⟩,⟨fun _ => m.heat.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).2.1⟩,⟨fun _ => m.lightLoss.slice fin,fun _ l => ae_of_all _ fun x =>
    (m.positive _ l x).2.2⟩,fun _ => m.other.slice fin,fun _ => (s.bounded_work p).slice fin,init⟩

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
