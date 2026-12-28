/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFineCube

/-! # Clipping the fine grid to a bounded control region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {r : ℝ} {D : Set Space}

theorem separated (r : ℝ) (s : Finset Index) : (s : Set Index).PairwiseDisjoint (box r) := by
  intro i _ j _ h
  exact disjoint_left.mpr fun _ a b => h ((cube_floor a).symm.trans (cube_floor b))

/-- The packing constant depends on the parent region only. Cells
meeting its boundary are retained and clipped in the integral. -/
theorem tiling (d : Regular D) (h : r ∈ Ioc (0:ℝ) 1) :
    ∃ s : Finset Index, (s.card:ℝ)*r^3 ≤ volume.real (thickening 3 D) ∧
      ∀ᵐ x ∂volume.restrict D, ∃ i ∈ s, x ∈ box r i := by
  have p := h.1
  have u : Bornology.IsBounded (pulled r D) := by
    have e : pulled r D = Dilation.back r⁻¹ ⁻¹' D := by
      ext x
      simp only [pulled,Dilation.back,mem_preimage,inv_inv]
    rw [e]
    exact (Dilation.scale_compact (inv_pos.mpr p) d.bd.isCompact_closure).isBounded.subset subset_closure
  have k : thickening 3 (pulled r D) ⊆ pulled r (thickening 3 D) := by
    intro x hx
    obtain ⟨y,hy,l⟩ := mem_thickening_iff.mp hx
    apply mem_thickening_iff.mpr
    refine ⟨r • y,hy,?_⟩
    rw [dist_smul₀,Real.norm_of_nonneg p.le]
    exact (mul_le_of_le_one_left dist_nonneg h.2).trans_lt l
  obtain ⟨s,g⟩ := Cuts.grid u k
  refine ⟨s,?_,?_⟩
  · have sub : (⋃ i ∈ s, box r i) ⊆ thickening 3 D := by
      intro x hx
      obtain ⟨i,hi,w⟩ := mem_iUnion₂.mp hx
      have e : r • Dilation.back r x ∈ thickening 3 D := g.inside i hi w
      rwa [Dilation.back,smul_inv_smul₀ p.ne'] at e
    have z := measureReal_mono (μ:=volume) sub d.bd.thickening.measure_lt_top.ne
    rw [measureReal_biUnion_finset (separated r s)
      (fun i _ => (box_regular h i).1.op.measurableSet)
      (fun i _ => (box_regular h i).1.bd.measure_lt_top.ne)] at z
    simpa only [box_volume p,Finset.sum_const,nsmul_eq_mul] using z
  have q : QuasiMeasurePreserving (Dilation.back r) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')
  have m : MeasurableSet (pulled r D) := d.op.measurableSet.preimage (by fun_prop)
  have w := (ae_restrict_iff' m).mp g.cover
  filter_upwards [ae_restrict_of_ae (q.ae w),ae_restrict_mem d.op.measurableSet] with x hx dx
  exact hx (show r • Dilation.back r x ∈ D by rwa [Dilation.back,smul_inv_smul₀ p.ne'])

def pieces (D : Set Space) (r : ℝ) (s : Finset Index) :=
  ⋃ i ∈ s, D ∩ box r i

theorem pieces_sub (D : Set Space) (r : ℝ) (s : Finset Index) :
    pieces D r s ⊆ D := iUnion₂_subset fun _ _ => inter_subset_left

theorem pieces_regular (d : Regular D) (h : r ∈ Ioc (0:ℝ) 1) (s : Finset Index) :
    Regular (pieces D r s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [pieces] using Cuts.empty
  | @insert i s _ ih =>
    rw [pieces,Finset.set_biUnion_insert]
    exact (d.inter (box_regular h i).1).union ih

theorem pieces_sum {f : Space → ℝ} (d : Regular D) (h : r ∈ Ioc (0:ℝ) 1)
    (s : Finset Index) (g : IntegrableOn f D) :
    (∫ z in pieces D r s, f z) = ∑ i ∈ s, ∫ z in D ∩ box r i, f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pieces]
  | @insert i s hi ih =>
    have j : Disjoint (D ∩ box r i) (pieces D r s) := by
      refine disjoint_left.mpr fun z hz hz' => ?_
      obtain ⟨l,m,_,p⟩ := mem_iUnion₂.mp hz'
      have e := (cube_floor hz.2).symm.trans (cube_floor p)
      exact hi (e.symm ▸ m)
    rw [Finset.sum_insert hi,← ih,pieces,Finset.set_biUnion_insert]
    exact setIntegral_union j (pieces_regular d h s).op.measurableSet
      (g.mono_set inter_subset_left) (g.mono_set (pieces_sub ..))

theorem pieces_all {s : Finset Index}
    (h : ∀ᵐ x ∂volume.restrict D, ∃ i ∈ s, x ∈ box r i)
    (d : Regular D) (f : Space → ℝ) :
    (∫ z in pieces D r s, f z) = ∫ z in D, f z := by
  apply setIntegral_congr_set
  filter_upwards [(ae_restrict_iff' d.op.measurableSet).mp h] with z hz
  exact ⟨fun w => pieces_sub D r s w,fun g => by
    obtain ⟨i,hi,a⟩ := hz g
    exact mem_iUnion₂.mpr ⟨i,hi,g,a⟩⟩

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
