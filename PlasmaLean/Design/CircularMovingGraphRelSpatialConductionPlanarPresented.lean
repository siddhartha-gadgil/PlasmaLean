/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarDisk

/-! # A common measurable current representative for moving probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet Pulse.Discrepancy.Comparison
variable {J : Set Space} {F G : Fin 6 → XP → ℝ} {A : ℕ → Fin 6 → XP → ℝ}

variable {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {T₀ : ℕ → ℝ} {b : ℕ → Space} {η : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {S : ℝ}
    {s : Rel.Transfer.Sensors}

/-- One jointly measurable representative suffices simultaneously at all
observation centers. Time slices of the kinetic state need agree only
almost everywhere. -/
def Presented (T e L : ℝ) (f : ℝ → Total) : Prop :=
  ∃ K : ℝ × Space → Space, Measurable K ∧
    Integrable K ((volume.restrict (Ioc 0 T)).prod volume) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      K (t,x) = kineticCurrent e L (f t) x

theorem presented (sample : Pulse.Sample T₀ f S L C b s par G₀ η g)
    {n : ℕ} (ht : T ≤ T₀ n) (e : ℝ) : Presented T e L (f n) := by
  let A (i) := Function.uncurry (G₀ i n)
  let Y := vectorCurrent e L A
  have k : Measurable Y := by
    unfold Y vectorCurrent currentOf
    refine Finset.measurable_sum _ (fun i _ => ?_)
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    have c : Continuous (fun p : Space => charges e i • V (masses i) p) :=
      (continuous_const (y := charges e i)).smul (V_smooth (masses_pos i)).continuous
    exact ((sample.meas i n).smul (c.comp continuous_snd).measurable).stronglyMeasurable
  let e₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv
  have p : MeasurePreserving e₀.symm
      ((volume.restrict (Ioc 0 T)).prod volume) (Maxwell.tube T univ) := by
    have h := MeasurePreserving.symm e₀ (Plane.section_preserving T
      (MeasurableSet.univ : MeasurableSet (univ : Set Space)))
    rwa [Measure.restrict_univ] at h
  have fin : FinitePhase T L univ A := by
    intro i
    have a := sample.integrable i n
    rw [Measure.volume_eq_prod] at a
    exact a.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  refine ⟨Y ∘ e₀.symm,k.comp p.measurable,
    p.integrable_comp_of_integrable (current_int fin masses_pos (charges e)),?_⟩
  have rep (i) : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      G₀ i n (WithLp.toLp 2 (t,x)) p = f n t (x,i,p) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) (sample.represents i n)
  filter_upwards [ae_all_iff.mpr rep] with t h
  filter_upwards [ae_all_iff.mpr h] with x hx
  change vectorCurrent e L A (WithLp.toLp 2 (t,x)) = _
  unfold vectorCurrent currentOf kineticCurrent
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hx i)] with p hp
  unfold A
  simp only [Function.uncurry,hp]

theorem Presented.shift {f : ℝ → Total} (a : Presented T e L f) (b : Space) :
    ∃ K : ℝ × Space → Space, Measurable K ∧
      Integrable K ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
        K (t,x) = kineticCurrent e L (f t) (x+b) := by
  obtain ⟨K,m,j,rep⟩ := a
  have p := measurePreserving_add_right volume b
  have q := (MeasurePreserving.id (volume.restrict (Ioc 0 T))).prod p
  refine ⟨_,m.comp q.measurable,q.integrable_comp_of_integrable j,?_⟩
  filter_upwards [rep] with t h using p.quasiMeasurePreserving.ae h

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
