/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumWeak

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel BoundedBox)
theorem Represents.positive {F : XP → ℝ} {i : Fin 6} {w : ℝ → Total} {T C : ℝ}
    (r : Represents T i w F) (mf : Measurable F)
    (bd : ∀ t ∈ Icc 0 T, Box C (w t))
    {K : Set Spacetime} (mk : MeasurableSet K) (sub : K ⊆ slab T) (P : ℝ) :
    ∀ᵐ z ∂(volume.restrict K).prod (Average.ν P), F z ∈ Icc 0 C := by
  let pred := fun z : (ℝ × Space) × Space =>
    z.1.1 ∈ Ioc 0 T → F (WithLp.toLp 2 z.1,z.2) ∈ Icc 0 C
  have mp := (WithLp.volume_preserving_toLp ℝ Space).prod (MeasurePreserving.id (volume : Measure Space))
  have ms : MeasurableSet {z | pred z} :=
    (measurableSet_Ioc.preimage measurable_fst.fst).imp
      (measurableSet_Icc.preimage (mf.comp mp.measurable))
  have a : ∀ᵐ z ∂volume.prod volume, pred z := by
    rw [Measure.volume_eq_prod]
    have k : ∀ᵐ z ∂(volume : Measure ℝ).prod ((volume : Measure Space).prod volume),
        pred (MeasurableEquiv.prodAssoc.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae (ms.preimage MeasurableEquiv.prodAssoc.symm.measurable)).mpr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp r] with t e
      by_cases g : t ∈ Ioc 0 T
      · apply (Measure.ae_prod_iff_ae_ae ((ms.preimage MeasurableEquiv.prodAssoc.symm.measurable).preimage (measurable_const.prodMk measurable_id))).mpr
        filter_upwards [e g,Measure.ae_ae_of_ae_prod (bd t (Ioc_subset_Icc_self g))] with x l b
        filter_upwards [l,Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod b) i] with v d h
        intro _
        change F (WithLp.toLp 2 (t,x),v) ∈ Icc 0 C
        rw [d]
        exact h
      exact Eventually.of_forall (fun _ h => (g h).elim)
    exact (measurePreserving_prodAssoc _ _ _).quasiMeasurePreserving.ae k
  have b := ((WithLp.volume_preserving_ofLp ℝ Space).prod
    (MeasurePreserving.id (volume : Measure Space))).quasiMeasurePreserving.ae a
  filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
    (show Average.ν P ≤ (volume : Measure Space) from Measure.restrict_le_self)) b,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem mk)] with z e hz
  exact e (Ioo_subset_Ioc_self (sub hz))

variable {σ : Measure Spacetime} [IsFiniteMeasure σ] {L : ℝ}
open scoped Classical in
def testWeight (S : Set Spacetime) (φ : Space → ℝ) (z : XP) : ℝ := if z.1 ∈ S then φ z.2 else 0

theorem testWeight_mem {S : Set Spacetime} (ms : MeasurableSet S)
    {φ : Space → ℝ} (d : Continuous φ) :
    MemLp (testWeight S φ) 2 (σ.prod (Average.ν L)) := by
  let : IsFiniteMeasure (Average.ν L) := ⟨by simp [Average.ν]; finiteness⟩
  have m : Measurable (testWeight S φ) := by
    unfold testWeight
    exact Measurable.ite (ms.preimage measurable_fst) (d.measurable.comp measurable_snd) measurable_const
  obtain ⟨A,b⟩ := (isCompact_closedBall (0 : Space) L).exists_bound_of_continuousOn d.continuousOn
  apply MemLp.of_bound m.aestronglyMeasurable |A|
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)]
    with z hz
  unfold testWeight
  split
  · exact (b _ hz).trans (le_abs_self _)
  simp

theorem testWeight_eq {S : Set Spacetime} (ms : MeasurableSet S)
    {φ : Space → ℝ} (d : Continuous φ) {F : Spacetime → Space → ℝ}
    (m : MemLp (Function.uncurry F) 2 (σ.prod (Average.ν L))) :
    (∫ z, testWeight S φ z * Function.uncurry F z ∂σ.prod (Average.ν L)) =
      ∫ x in S, Kernel.Local.average (Average.ν L) φ F x ∂σ := by
  have i : Integrable (fun z => testWeight S φ z * Function.uncurry F z)
      (σ.prod (Average.ν L)) := (testWeight_mem ms d).integrable_mul m
  rw [integral_prod _ i,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ S <;> simp [testWeight,Kernel.Local.average,h]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
