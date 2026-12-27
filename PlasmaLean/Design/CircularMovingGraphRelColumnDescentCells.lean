/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentPhase

/-! # Transfer of phase constraints and reaction cells to the line -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone
open Kernel.Local.Reaction
namespace Column

variable {T C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {P : Parameters} {s : Transfer.Sensors}

/-- Equality of the full momentum fibers after the common zero
extension. Every nonlinear cell functional can now be transported. -/
theorem Symmetric.cells (h : Symmetric T b L g)
    (m : ∀ i, Pulse.LimitBox C (g i)) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Space), Cylinder b u.2 →
      cellsOf L (linePhase b g) (u.1,u.2 2) = cellsOf L g (WithLp.toLp 2 u) := by
  filter_upwards [h.slots (fun i => (m i).1)] with u d a
  have e := (linePhase_box (b:=b) m).data (u.1,u.2 2) L
  symm
  apply cellOf_eq
  · intro i
    filter_upwards [ae_restrict_of_ae (species_ae e i),ae_restrict_mem measurableSet_closedBall,
      d a i] with p j v r
    rw [j,crop,indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,v⟩)]
    exact r.symm
  filter_upwards [e] with y j l
  rw [j,crop,indicator_of_notMem (show y ∉ allSlots L from fun u => l u.2)]

theorem linePhase_zero {z : ℝ × ℝ} (o : b-2 < |z.2|) :
    cellsOf L (linePhase b g) z = 0 := by
  apply cellOf_eq
  · intro i
    apply ae_restrict_of_ae
    filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p e
    rw [linePhase_off _ o,e]
    rfl
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with _ e _
  exact e

theorem stack_preserving :
    MeasurePreserving (Function.uncurry stack) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact Lateral.split.symm.measurePreserving.comp (WithLp.volume_preserving_toLp Tangent ℝ)

theorem cylinder_preserving (T : ℝ) :
    MeasurePreserving (fun q : (ℝ × ℝ) × Tangent => (q.1.1,stack q.2 q.1.2))
      ((Planar.slab T).prod volume) ((volume.restrict (Ioc 0 T)).prod volume) :=
  ((MeasurePreserving.id _).prod (stack_preserving.comp Measure.measurePreserving_swap)).comp
    (measurePreserving_prodAssoc _ _ _)

/-- Restriction to the open spacetime slab is compatible with Cartesian
time and space variables. The endpoint discarded here has zero measure. -/
theorem slab_cartesian {p : Spacetime → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Pulse.slab T), p x) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Space),
      p (WithLp.toLp 2 u) := by
  have ms : MeasurableSet (Pulse.slab T) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  rw [ae_restrict_iff' ms] at h
  have a := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at a
  have d : (volume.restrict (Ioc 0 T)).prod (volume : Measure Space) ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [a.filter_mono (ae_mono d),Measure.quasiMeasurePreserving_fst.ae e] with u v w
  exact v w

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
