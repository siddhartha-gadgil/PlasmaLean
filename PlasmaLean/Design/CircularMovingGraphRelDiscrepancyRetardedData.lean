/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMoments

/-! # Conditions on the physical discrepancy and integrability at zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet
open Column.Change.Wedge
variable {T L C t B : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Remove.Domain → ℝ}
    {u : Coordinates} {D : Set Space} {F Q : Slots ℝ} {G : Slots Space} {f : Cone.Box}

abbrev region (t : ℝ) (D : Set Space) := volume.restrict (sectionSet t D)
abbrev phaseMeasure (t L : ℝ) (D : Set Space) := sectionMeasure t D (closedBall (0:Space) L)

def esc (F : Slots ℝ) (α : Fin 6 → ℝ) (i : Fin 6) (y : XP) :=
  |F i y| * price α i y.2

theorem finite_price (α : Fin 6 → ℝ) (cp : IsCompact D)
    (w : Packet.Discrepancy T L C m) (le : t ≤ T) (i : Fin 6)
    (f : Integrable (F i) (phaseMeasure t L D))
    (d : ∀ᵐ y ∂phaseMeasure t L D, |F i y| ≤ pulled u m i y) :
    Integrable (esc F α i) (phaseMeasure t L D) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t cp
  have j : IntegrableOn (fun p : Space => C / ‖p‖^2) (closedBall 0 L) :=
    (AngleTest.majorant (L+1) C).mono_set (closedBall_subset_ball (lt_add_one _))
  have a : Measurable (price α i) := by
    unfold price
    by_cases q : 0 < α i
    · simp only [q,ite_true]
      fun_prop
    · simp only [q,ite_false]
      exact measurable_const
  refine (j.comp_snd (region t D)).mono' (f.abs.aestronglyMeasurable.mul
    (a.comp measurable_snd).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (section_meas t cp.measurableSet)),d] with y hy dy
  have h := dy.trans (w.bound i (Rotate.change u y) ⟨hy.1.1,hy.1.2.le.trans le⟩).2
  change ‖|F i y| * price α i y.2‖ ≤ C / ‖y.2‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (price_nonneg ..))]
  refine (mul_le_mul_of_nonneg_right h (price_nonneg ..)).trans ?_
  unfold price
  have := w.size
  split
  · exact le_of_eq (by ring)
  · rw [mul_zero]
    positivity

structure Data (t L : ℝ) (D : Set Space) (F Q : Slots ℝ) (G : Slots Space)
    (u : Coordinates) (m : Fin 6 → Remove.Domain → ℝ) (f : Cone.Box) (B : ℝ) : Prop where
  phase : ∀ i, Integrable (F i) (phaseMeasure t L D)
  source : ∀ i, Integrable (Q i) (phaseMeasure t L D)
  force : ∀ i, Integrable (G i) (phaseMeasure t L D)
  diff : ∀ i, ∀ᵐ y ∂phaseMeasure t L D, |F i y| ≤ pulled u m i y
  reaction : ∀ᵐ x ∂region t D, plain Q L x ≤ B * plain F L x
  velocity : ∀ i, ∀ᵐ y ∂phaseMeasure t L D, ‖G i y‖ ≤ B * (|F i y| + lift u f y.1)

theorem Data.finite (a : Data t L D F Q G u m f B) (α : Fin 6 → ℝ)
    (cp : IsCompact D) (w : Packet.Discrepancy T L C m) (le : t ≤ T) (i : Fin 6) :
    Integrable (cost α F Q G t i) (phaseMeasure t L D) := by
  have s := (((a.force i).norm.add (finite_price α cp w le i (a.phase i) (a.diff i))).add
    (a.source i).abs)
  refine (a.phase i).abs.add (s.bdd_mul (show AEStronglyMeasurable
    (fun y : XP => t-y.1.fst) (phaseMeasure t L D) from
      (show Continuous (fun y : XP => t-y.1.fst) by fun_prop).aestronglyMeasurable) (c:=t) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (section_meas t cp.measurableSet))] with y hy
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hy.1.2.le)]
  exact sub_le_self _ hy.1.1.le

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
