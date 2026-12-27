/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActionField
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCompact

/-! # Spatial Kato integrals on bounded phase patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy
open Column.Sheet.Coordinates Column.Change.WeakSpin
open Average (Spacetime)

def sectionSet (A : ℝ) (D : Set Space) := {y : Spacetime | y.fst ∈ Ioo 0 A ∧ y.snd ∈ D}

abbrev sectionMeasure (A : ℝ) (D K : Set Space) :=
  (volume.restrict (sectionSet A D)).prod (volume.restrict K)

def unpack : XP ≃ᵐ ℝ × Point :=
  (MeasurableEquiv.prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).toHomeomorph.toMeasurableEquiv
    (MeasurableEquiv.refl Space)).trans MeasurableEquiv.prodAssoc

variable {D K : Set Space} {A : ℝ}

theorem unpack_preserving (A : ℝ) (md : MeasurableSet D) {K : Set Space} :
    MeasurePreserving unpack (sectionMeasure A D K) (localZone A (D ×ˢ K)) := by
  have m := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=A)).prod md)
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at m
  rw [localZone,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (measurePreserving_prodAssoc _ _ _).comp (m.prod (MeasurePreserving.id _))


theorem section_small_iff (md : MeasurableSet D) {g : ℕ → ℝ × Point → ℝ} :
    SmallL1 (sectionMeasure A D K) (fun n y => g n (y.1.fst,y.1.snd,y.2)) ↔
    SmallL1 (localZone A (D ×ˢ K)) g := by
  have mp := unpack_preserving A md (K:=K)
  have h := unpack.measurableEmbedding
  have e (n) : (∫ y, |g n (y.1.fst,y.1.snd,y.2)| ∂sectionMeasure A D K) =
      ∫ z, |g n z| ∂localZone A (D ×ˢ K) :=
    mp.integral_comp h (fun z => |g n z|)
  constructor
  · intro a
    exact ⟨fun n => (mp.integrable_comp_emb h).mp (a.finite n), a.limit.congr e⟩
  intro a
  exact ⟨fun n => (mp.integrable_comp_emb h).mpr (a.finite n),
    a.limit.congr fun n => (e n).symm⟩

theorem integral_restricted {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ} {D : Set X} (md : MeasurableSet D)
    (off : ∀ᵐ x ∂μ, x ∉ D → F x = 0) :
    (∫ x, F x ∂μ) = ∫ x in D, F x ∂μ := by
  rw [← integral_indicator md]
  apply integral_congr_ae
  filter_upwards [off] with x h
  by_cases e : x ∈ D
  · exact (indicator_of_mem e F).symm
  exact (h e).trans (indicator_of_notMem e F).symm

theorem section_integral {F : Fin 6 → XP → ℝ} (md : MeasurableSet D)
    (mk : MeasurableSet K) (m : ∀ i, Integrable (F i) (sectionMeasure A D K))
    (off : ∀ᵐ t ∂volume.restrict (Ioc 0 A), ∀ᵐ x : Space, ∀ i, ∀ᵐ p : Space,
      (x,p) ∉ D ×ˢ K → F i (WithLp.toLp 2 (t,x),p) = 0) :
    (∫ t in Ioc 0 A, ∫ x, ∑ i, ∫ p, F i (WithLp.toLp 2 (t,x),p)) =
      ∑ i, ∫ y, F i y ∂sectionMeasure A D K := by
  let U := fun i (z : ℝ × Point) => F i (WithLp.toLp 2 (z.1,z.2.1),z.2.2)
  let μ := (volume.restrict (Ioc 0 A)).prod ((volume.restrict D).prod (volume.restrict K))
  have eq : localZone A (D ×ˢ K) = μ := by
    rw [localZone,Measure.volume_eq_prod,← Measure.prod_restrict]
  have mp := unpack_preserving A md (K:=K)
  rw [eq] at mp
  have int (i) : Integrable (U i) μ :=
    (mp.integrable_comp_emb unpack.measurableEmbedding).mp (m i)
  have e (i) : (∫ y, F i y ∂sectionMeasure A D K) = ∫ z, U i z ∂μ :=
    mp.integral_comp unpack.measurableEmbedding (U i)
  unfold μ at int e
  simp_rw [e, fun i => integral_prod _ (int i)]
  rw [← integral_finsetSum _ (fun i _ => (int i).integral_prod_left)]
  apply integral_congr_ae
  filter_upwards [off,ae_all_iff.mpr (fun i => (int i).prod_right_ae)] with t h a
  have zero : ∀ᵐ x : Space, x ∉ D → (∑ i, ∫ p, F i (WithLp.toLp 2 (t,x),p)) = 0 := by
    filter_upwards [h] with x hx ex
    apply Finset.sum_eq_zero
    intro i _
    exact integral_eq_zero_of_ae ((hx i).mono fun p hp => hp fun m => ex m.1)
  rw [integral_restricted md zero]
  simp_rw [fun i => integral_prod _ (a i)]
  rw [← integral_finsetSum _ (fun i _ => (a i).integral_prod_left)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with x hx
  exact Finset.sum_congr rfl fun i _ =>
    integral_restricted mk ((hx i).mono fun _ l d => l fun y => d y.2)

theorem section_meas (A : ℝ) (md : MeasurableSet D) :
    MeasurableSet (sectionSet A D) :=
  (measurableSet_Ioo.preimage (WithLp.continuous_fst ..).measurable).inter
    (md.preimage (WithLp.continuous_snd ..).measurable)

theorem section_restrict {K' : Set Space} (mk : MeasurableSet K) (inc : K ⊆ K') :
    (sectionMeasure A D K').restrict (Prod.snd ⁻¹' K) = sectionMeasure A D K := by
  rw [sectionMeasure,← univ_prod,← Measure.prod_restrict,Measure.restrict_univ,
    Measure.restrict_restrict mk,inter_eq_left.mpr inc]

theorem section_extend {K' : Set Space} {F : XP → ℝ}
    (mk : MeasurableSet K) (inc : K ⊆ K')
    (off : ∀ᵐ y ∂sectionMeasure A D K', y.2 ∉ K → F y = 0) :
    (Integrable F (sectionMeasure A D K) ↔ Integrable F (sectionMeasure A D K')) ∧
    (∫ y, F y ∂sectionMeasure A D K) = ∫ y, F y ∂sectionMeasure A D K' := by
  rw [← section_restrict mk inc]
  have m : MeasurableSet ((Prod.snd : XP → Space) ⁻¹' K) := mk.preimage measurable_snd
  refine ⟨?_,(integral_restricted m off).symm⟩
  constructor
  · intro h
    apply (integrable_indicator_iff m |>.mpr h).congr
    filter_upwards [off] with y e
    by_cases hy : y.2 ∈ K
    · exact indicator_of_mem (show y ∈ Prod.snd ⁻¹' K from hy) F
    exact (indicator_of_notMem (show y ∉ Prod.snd ⁻¹' K from hy) F).trans (e hy).symm
  exact fun h => h.restrict

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
