/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticOne

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

theorem stopped_strip {S : ℝ} (l : T ≤ S)
    (st : ∀ᵐ z ∂volume.restrict (Pulse.slab S), StoppedCell P s L (cellsOf L g z)) :
    ∀ᵐ z ∂strip T, StoppedCell P s L (cellsOf L g (WithLp.toLp 2 z)) := by
  have a := (ae_restrict_iff' (show MeasurableSet (Pulse.slab S) from
    measurableSet_Ioo.preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.fst.measurable)).mp st
  have v := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae a
  have m : strip T ≤ volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have j : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have t : ∀ᵐ z ∂strip T, z.1 ∈ Ioo 0 T := Measure.quasiMeasurePreserving_fst.ae j
  filter_upwards [ae_mono m v,t] with z hz ht
  exact hz ⟨ht.1,ht.2.trans_le l⟩

/-- The prescribed field product law suffices on C² tests. No separate
integrability of the angular action at the terminal slice is required. -/
theorem ProductLaw.tested3 (h : ProductLaw 2 b T e L d P ν E B u₀ g)
    (p : 2 < b) (t : 0 ≤ T) {S : ℝ} (l : T ≤ S)
    (st : ∀ᵐ z ∂volume.restrict (Pulse.slab S), StoppedCell P s L (cellsOf L g z))
    {E' B' : ℝ × ℝ → Space} {U : ℝ → Cell}
    (j : ∀ᵐ z ∂strip T, Cylinder b z.2 →
      E z = E' (z.1,z.2 2) ∧ B z = B' (z.1,z.2 2))
    (a : ∀ᵐ x, Cylinder b x → u₀ x = U (x 2))
    (off : ∀ᵐ z ∂strip T, ‖lateral z.2‖ ≤ 1 → b-2 < |z.2 2| →
      cellsOf L g (WithLp.toLp 2 z) = 0)
    (vac : ∀ᵐ x, ‖lateral x‖ ≤ 1 → b-2 < |x 2| → u₀ x = 0 ∧ U (x 2) = 0) :
    Tested3 T e L d P ν E' B' U g :=
  (h.one p t (stopped_strip l st)).central p j a off vac

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
