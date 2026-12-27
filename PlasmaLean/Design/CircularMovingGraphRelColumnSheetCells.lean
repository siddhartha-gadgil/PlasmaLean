/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetReactionLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetMeasure

/-! # Lifting physical cells into oriented coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff
open Average (Spacetime)
open Change
namespace Coordinates

variable (c : Coordinates)
    {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}


def normalPoint (x : Spacetime) := (x.fst,c.axial x.snd)

theorem normal_ae {p : ℝ × ℝ → Prop} (a : ∀ᵐ z ∂Planar.slab T, p z) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), p (c.normalPoint x) := by
  have m := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=T)).prod (MeasurableSet.univ (α:=Space)))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at m
  have a' : ∀ᵐ z ∂(volume.restrict (Ioo 0 T)).prod (volume : Measure ℝ), p z := by
    unfold Planar.slab at a
    exact ae_mono (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) le_rfl) a
  let μ := volume.restrict (Ioo 0 T)
  have j := (measurePreserving_prodAssoc volume μ volume).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
      (((measurePreserving_prodAssoc μ volume volume).symm _).comp
        ((MeasurePreserving.id μ).prod c.frame_preserving)))
  have e : WithLp.ofLp ⁻¹' (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) = Pulse.slab T := by
    ext x
    simp [Pulse.slab]
  rw [e] at m
  exact (j.comp m).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae a')

def phase (i : Fin 6) (x : Spacetime) (p : Space) :=
  speciesPhase r i x.fst (c.axial x.snd,c.O p)

def source (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (x : Spacetime) (p : Space) :=
  Change.slice (Q i) x.fst (c.axial x.snd,c.O p)

theorem measurable_lift {g : ℝ × ℝ → Space → ℝ} (m : Measurable (Function.uncurry g)) :
    Measurable (fun z : Spacetime × Space => g (c.normalPoint z.1) (c.O z.2)) :=
  m.comp (show Measurable (fun z : Spacetime × Space => (c.normalPoint z.1,c.O z.2)) from
    (by unfold normalPoint axial; fun_prop))

theorem phase_off (i : Fin 6) (x : Spacetime) (p : Space) (h : p ∉ closedBall (0:Space) L) :
    c.phase r i x p = 0 := by
  have q : c.O p ∉ closedBall (0:Space) L := by simpa using h
  exact indicator_of_notMem q _

theorem limit_box (i : Fin 6) : Pulse.LimitBox r.C (c.phase r i) := by
  have f := r.solution.bounds.phase
  refine ⟨c.measurable_lift (density_meas f i L),fun x p => ?_⟩
  by_cases a : p ∈ closedBall (0:Space) L
  · have b : c.O p ∈ closedBall (0:Space) L := by simpa using a
    unfold phase speciesPhase Change.slice Change.density
    rw [indicator_of_mem b]
    exact (f i).2 _ _
  rw [c.phase_off r i x p a]
  have j := (f i).2 (0,0) 0
  exact ⟨le_rfl,j.1.trans j.2⟩

theorem source_meas (src : SourceRep T L d par (linePhase r.b r.g) Q) (i : Fin 6) :
    Measurable (Function.uncurry (c.source Q i)) :=
  c.measurable_lift (src.meas i)


theorem slot_ae (x : Spacetime) (i : Fin 6) :
    c.phase r i x =ᵐ[volume] (fun p => rotate c.O (cellsOf L (linePhase r.b r.g)
      (c.normalPoint x)) (i,p)) := by
  have a := density_slot r.solution.bounds.phase i L (c.normalPoint x)
  filter_upwards [c.O.measurePreserving.quasiMeasurePreserving.ae a,
    rotate_slot c.O (cellsOf L (linePhase r.b r.g) (c.normalPoint x)) i] with p m n
  exact m.symm.trans n.symm

theorem cells (x : Spacetime) :
    cellsOf L (c.phase r) x = rotate c.O (cellsOf L (linePhase r.b r.g) (c.normalPoint x)) := by
  let u := rotate c.O (cellsOf L (linePhase r.b r.g) (c.normalPoint x))
  have a : crop L (Function.uncurry (fun i => c.phase r i x)) =ᵐ[Species.μ] ⇑u := by
    apply all_species_ae
    intro i
    filter_upwards [c.slot_ae r x i] with p e
    unfold crop
    by_cases h : p ∈ closedBall (0:Space) L
    · rw [indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,h⟩)]
      exact e
    rw [indicator_of_notMem (show (i,p) ∉ allSlots L from fun l => h l.2)]
    exact (c.phase_off r i x p h).symm.trans e
  have j := (memLp_one_iff_integrable.mp (Lp.memLp u)).congr a.symm
  unfold cellsOf cellOf
  rw [dite_eq_left j]
  exact Lp.ext (j.coeFn_toL1.trans a)

theorem packed_ae :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), Kinetic.Packed par r.C L (cellsOf L (c.phase r) x) := by
  filter_upwards [c.normal_ae r.solution.bounds.packed] with x h
  rw [c.cells r x]
  exact packed c.O h

theorem source_ae (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), ∀ i, ∀ᵐ p,
      c.source Q i x p = rawLaw d par (cellsOf L (c.phase r) x) (i,p) := by
  filter_upwards [c.normal_ae r.solution.bounds.packed,c.normal_ae src.eq] with x h a
  intro i
  rw [c.cells r x]
  filter_upwards [raw_slot c.O d h i,
    c.O.measurePreserving.quasiMeasurePreserving.ae (a i)] with p b e
  exact e.trans b.symm

end Coordinates

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
