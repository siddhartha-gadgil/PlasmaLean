/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRepresentative

/-! # Uniform cap for all-time thermal densities and signed gains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- Simultaneous representatives of the particles and the complete local
reaction. The source cap can be larger than the phase cap. -/
structure Profiles (b : Calibrated) (P : Parameters) (w : ℝ → Space → Cell)
    (M N R : ℝ) where
  f : Fin 6 → PhaseMoment.Field ℝ
  Q : Fin 6 → PhaseMoment.Field ℝ
  meas_f : ∀ i, Measurable (fun z : (ℝ × Space) × Space => f i z.1.1 z.1.2 z.2)
  meas_Q : ∀ i, Measurable (fun z : (ℝ × Space) × Space => Q i z.1.1 z.1.2 z.2)
  phase : ∀ i t x, Matches R i (w t x) (f i t x)
  source : ∀ i t x, Matches R i (rawLaw b P (w t x)) (Q i t x)
  bounds : ∀ i t x, ∀ᵐ p ∂PhaseMoment.cap R, f i t x p ∈ Icc 0 M ∧ ‖Q i t x p‖ ≤ N

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {L S R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {G : Total} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {w : ℝ → Space → Cell}

/-- Bounds can be fixed before varying the spatial data or the solution. -/
theorem profiles (b : Calibrated) (P : Parameters) (L : ℝ) (pm : 0 ≤ M) :
    ∃ N D : ℝ, 0 ≤ N ∧ L < D ∧ 0 < D ∧
    ∀ {m q rate S R g G U H J w}, Every.Traces b P m q rate S L R M g G U H J w →
      Nonempty (Profiles b P w M N D) := by
  obtain ⟨A,l,s⟩ := Planar.Kinetic.raw_support P M L pm b
  obtain ⟨N,pn,n⟩ := raw_amplitude P M L b pm
  obtain ⟨F,c,e⟩ := Change.raw_continuous P M L b pm
  let D := |A|+1
  have ad : A < D := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨N,D,pn,l.trans_lt ad,by unfold D; positivity,?_⟩
  intro m q rate S R g G U H J w r
  have packed (t x) : Planar.Kinetic.Packed P M L (w t x) :=
    ⟨pm,r.box t x,r.fuel t x,r.support t x⟩
  obtain ⟨X,mx,ex⟩ := every_rep r.meas
  obtain ⟨Y,my,ey⟩ := every_rep (c.comp_stronglyMeasurable r.meas)
  refine ⟨fun i t x p => X (t,x) (i,p),fun i t x p => Y (t,x) (i,p),
    fun i => mx.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),
    fun i => my.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)),?_,?_,?_⟩
  · intro i t x
    filter_upwards [species_ae (ex (t,x)) i,species_ae (r.support t x) i] with p eq out
    by_cases hp : p ∈ ball (0:Space) D
    · rw [indicator_of_mem hp]; exact eq
    rw [indicator_of_notMem hp]
    exact out (fun h => hp (closedBall_subset_ball (l.trans_lt ad) h))
  · intro i t x
    filter_upwards [species_ae ((e _ (packed t x)).symm.trans (ey (t,x))) i,
      species_ae (s _ (packed t x)) i] with p eq out
    by_cases hp : p ∈ ball (0:Space) D
    · rw [indicator_of_mem hp]; exact eq
    rw [indicator_of_notMem hp]
    exact out (fun h => hp (closedBall_subset_ball ad h))
  intro i t x
  apply ae_restrict_of_ae
  filter_upwards [species_ae (ex (t,x)) i,species_ae (r.box t x) i,
    species_ae ((e _ (packed t x)).symm.trans (ey (t,x))) i,
    species_ae (n _ (packed t x)) i] with p a f j y
  rw [← a,← j]
  exact ⟨f,y⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
