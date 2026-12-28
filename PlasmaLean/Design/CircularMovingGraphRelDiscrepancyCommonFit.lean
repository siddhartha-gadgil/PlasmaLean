/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonBox

/-! # Identification of both common representatives on every patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

/-- One cut-off comparison, valid on every compact patch of this domain. -/
structure Fits (t : ℝ) (A : Set Space) (U : Spacetime → Values) (W : SpaceSlots)
    (m : Fin 6 → Remove.Domain → ℝ) (f : Cone.Box) : Prop where
  phase : ∀ i R, ∀ᵐ y ∂phaseMeasure t R A, |c.axial y.1.snd| ≤ T+2 →
    W i y.1 y.2 = pulled c m i y
  field : ∀ᵐ y ∂region t A, |c.axial y.snd| ≤ T+2 → fieldGap c r U y = lift c f y
  edge : ∀ᵐ y ∂region t A, y.fst < |c.axial y.snd| → |c.axial y.snd| ≤ T+2 →
    fieldGap c r U y = 0

theorem fitted {E : Spacetime → Values} (m : Measurable E) (s : E =ᵐ[region T A] U)
    (a : MeasurableSet A) (p : ∀ᵐ y ∂region T A, ‖U y‖ ≤ B) (q : Quiet c r T A U W)
    (w : ∀ i, LimitBox C (W i)) (o : ∀ i x p, p ∉ closedBall (0:Space) L → W i x p = 0) :
    Fits c r T A U W (interiorPhase c W) (box c r B m) := by
  refine ⟨q.phase c r w o,?_,q.mono fun _ h u v => (h u v).1⟩
  filter_upwards [p,s,q,ae_restrict_of_ae (not_characteristic c),
    ae_restrict_mem (section_meas T a)] with y hy e l n d h
  rw [value,show fieldGap c r E y = fieldGap c r U y by rw [fieldGap,fieldGap,e]]
  rcases lt_or_gt_of_ne n with j | j
  · rw [ite_eq_right j.not_gt]
    exact (l j h).1
  rw [ite_eq_left j,min_eq_left (gap_bound c r (Ioo_subset_Icc_self d.1) hy)]

theorem Fits.smaller {A' : Set Space} (h : Fits c r T A U W m f)
    (p : t ≤ T) (s : A' ⊆ A) : Fits c r t A' U W m f := by
  have u : region t A' ≤ region T A := Measure.restrict_mono
    (show sectionSet t A' ⊆ sectionSet T A from
      fun _ x => ⟨Ioo_subset_Ioo_right p x.1,s x.2⟩) le_rfl
  exact ⟨fun i R => ae_mono (Measure.prod_mono u le_rfl) (h.phase i R),
    ae_mono u h.field,ae_mono u h.edge⟩

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
