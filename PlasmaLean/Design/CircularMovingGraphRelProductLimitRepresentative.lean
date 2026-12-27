/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitObservations
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumAll

/-! # From the actual pulse to momentum observation bounds -/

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

variable {K : Set Spacetime} {T R B : ℝ} {i : Fin 6} {w : ℝ → Total} {F : XP → ℝ}

/-- A phase or fuel ceiling known at every time of the pulse transfers to
a jointly measurable representative on an interior space-time region. -/
theorem representative_ceiling (r : Mild.Pulse.Represents T i w F) (m : Measurable F)
    (a : ∀ t ∈ Icc 0 T, ∀ᵐ x : Space, ∀ᵐ v : Space, w t (x,i,v) ∈ Icc 0 B)
    (mk : MeasurableSet K) (k : K ⊆ Mild.Pulse.slab T) (R : ℝ) :
    ∀ᵐ z ∂(volume.restrict K).prod (Average.ν R), F z ∈ Icc 0 B := by
  let pred := fun z : (ℝ × Space) × Space =>
    z.1.1 ∈ Ioc 0 T → F (WithLp.toLp 2 z.1,z.2) ∈ Icc 0 B
  have mp := (WithLp.volume_preserving_toLp ℝ Space).prod
    (MeasurePreserving.id (volume : Measure Space))
  have ms : MeasurableSet {z | pred z} :=
    (measurableSet_Ioc.preimage measurable_fst.fst).imp
      (measurableSet_Icc.preimage (m.comp mp.measurable))
  have h : ∀ᵐ z ∂volume.prod volume, pred z := by
    rw [Measure.volume_eq_prod]
    let e := @MeasurableEquiv.prodAssoc ℝ Space Space _ _ _
    have g : ∀ᵐ z ∂(volume : Measure ℝ).prod ((volume : Measure Space).prod volume),
        pred (e.symm z) := by
      have j := ms.preimage e.symm.measurable
      apply (Measure.ae_prod_iff_ae_ae j).mpr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp r] with t v
      by_cases b : t ∈ Ioc 0 T
      · apply (Measure.ae_prod_iff_ae_ae
          (j.preimage (measurable_const.prodMk measurable_id))).mpr
        filter_upwards [v b,a t (Ioc_subset_Icc_self b)] with x f d
        filter_upwards [f,d] with p l u
        intro _
        change F (WithLp.toLp 2 (t,x),p) ∈ Icc 0 B
        rwa [l]
      exact ae_of_all _ fun _ u => (b u).elim
    exact (measurePreserving_prodAssoc _ _ _).quasiMeasurePreserving.ae g
  have d := ((WithLp.volume_preserving_ofLp ℝ Space).prod
    (MeasurePreserving.id (volume : Measure Space))).quasiMeasurePreserving.ae h
  have j : (volume.restrict K).prod (Average.ν R) ≤ (volume : Measure Spacetime).prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono j d,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem mk)]
    with z e v
  exact e (Ioo_subset_Ioc_self (k v))

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
