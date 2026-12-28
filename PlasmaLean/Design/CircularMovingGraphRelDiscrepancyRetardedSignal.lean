/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedPlanarIdentity

/-! # The actual bounded planar field in the momentum derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction
variable (c : Coordinates) {t T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {E B : Spacetime → Space} {F : Slots ℝ}

theorem kicks_int (q : Fin 6 → ℝ)
    (ie : Integrable E (region t A)) (ib : Integrable B (region t A))
    (mf : ∀ i, Measurable (F i))
    (hf : ∀ i, ∀ᵐ y ∂phaseMeasure t R A, ‖F i y‖ ≤ C) (i : Fin 6) :
    Integrable (kicks masses q E B F i) (phaseMeasure t R A) := by
  let ν := volume.restrict (closedBall (0:Space) R)
  have : IsFiniteMeasure ν := ⟨by simp [ν]; finiteness⟩
  have b := ib.comp_fst ν
  have v : Continuous (fun y : XP => Average.V (masses i) y.2) :=
    (Average.V_smooth (masses_pos i)).continuous.comp continuous_snd
  have x : Integrable (fun y : XP => cross (Average.V (masses i) y.2) (B y.1))
      (phaseMeasure t R A) := by
    refine b.norm.mono' (continuous_cross.comp_aestronglyMeasurable
      (v.aestronglyMeasurable.prodMk b.aestronglyMeasurable)) ?_
    filter_upwards with y
    exact (norm_cross_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound (masses_pos i) _))
  exact (((ie.comp_fst ν).add x).smul (q i)).bdd_smul C
    (mf i).aestronglyMeasurable (hf i)

theorem raised_int (h : IsCompact A) (lt : t ≤ T) {U : ℝ × ℝ → Space}
    (m : Measurable U) (b : ∀ t ∈ Icc 0 T, ∀ z, ‖U (t,z)‖ ≤ C) :
    Integrable (raisedField c U) (region t A) := by
  have : IsFiniteMeasure (region t A) := Comparison.section_finite t h
  have x : Continuous c.normalPoint := by unfold Coordinates.normalPoint Coordinates.axial; fun_prop
  refine Integrable.of_bound (c.O.symm.continuous.measurable.comp
    (m.comp x.measurable)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (section_meas t h.measurableSet)] with y p
  rw [raisedField,c.O.symm.norm_map]
  exact b y.fst ⟨p.1.1.le,p.1.2.le.trans lt⟩ _

theorem signal_prefix (a : t ∈ Ioo 0 T) :
    Kinetic.Tested t e L d par (fun i p => angle i ‖p‖) (signalE r) (signalB r)
      (lineLaunch l r₀ Z) (linePhase r.b r.g) := by
  intro f hf φ v b m n u
  refine (r.solution.tested t a f hf φ v b m n u).congr ?_ EventuallyEq.rfl EventuallyEq.rfl
  have l : Planar.slab t ≤ Planar.slab T :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right a.2.le) le_rfl) le_rfl
  filter_upwards [ae_mono l (signal_eq r)] with x eq
  rw [← eq.1,← eq.2]
  rfl
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
