/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedKicks

/-! # Integrability of the three signed discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {t S T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {g G : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}

theorem source_int (h : IsCompact A) (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law S L s par d (cropped L g) G) (i : Fin 6) :
    Integrable ((slots G - slots (c.source Q)) i) (phaseMeasure t R A) := by
  have : IsFiniteMeasure (region t A) := Comparison.section_finite t h
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  obtain ⟨N,_,b⟩ := law.bound
  obtain ⟨W,_,a⟩ := src.bound
  exact (Integrable.of_bound (law.meas i).aestronglyMeasurable N
    (ae_of_all _ fun y => b i y.1 y.2)).sub (Integrable.of_bound
      (c.source_meas r src i).aestronglyMeasurable W
      (ae_of_all _ fun y => a i (c.normalPoint y.1) (c.O y.2)))

theorem phase_int (h : IsCompact A) (w : Sample τ f S L C a s par F z g) (i : Fin 6) :
    Integrable ((slots (cropped L g) - slots (c.phase r)) i) (phaseMeasure t R A) := by
  have : IsFiniteMeasure (region t A) := Comparison.section_finite t h
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  have u := cropped_limit L w.bound i
  have b := c.limit_box r i
  exact (Integrable.of_bound u.1.aestronglyMeasurable C (ae_of_all _ fun y =>
    (Real.norm_of_nonneg (u.2 y.1 y.2).1).trans_le (u.2 y.1 y.2).2)).sub
    (Integrable.of_bound b.1.aestronglyMeasurable r.C (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (b.2 y.1 y.2).1).trans_le (b.2 y.1 y.2).2))

def forceGap (g : SpaceSlots) (X Y : Spacetime → Space) :=
  kicks masses (charges e) X Y (slots g) -
    kicks masses (charges e) (raisedField c (signalE r)) (raisedField c (signalB r))
      (slots (c.phase r))

theorem force_int (h : IsCompact A) (w : Sample τ f S L C a s par F z g)
    (lt : t ≤ T) {X Y : Spacetime → Space}
    (ix : Integrable X (region t A)) (iy : Integrable Y (region t A)) (i : Fin 6) :
    Integrable (forceGap c r (cropped L g) X Y i) (phaseMeasure t R A) := by
  have ie := raised_int c h lt (signal_meas r).1 fun a b z => (signal_bound r a b z).1
  have ib := raised_int c h lt (signal_meas r).2 fun a b z => (signal_bound r a b z).2
  refine Integrable.sub (kicks_int _ ix iy (fun l => (cropped_limit L w.bound l).1)
    (C:=C) ?_ i) (kicks_int _ ie ib (fun l => (c.limit_box r l).1) (C:=r.C) ?_ i)
  · exact fun l => ae_of_all _ fun y =>
      (Real.norm_of_nonneg ((cropped_limit L w.bound l).2 y.1 y.2).1).trans_le
        ((cropped_limit L w.bound l).2 y.1 y.2).2
  exact fun l => ae_of_all _ fun y =>
    (Real.norm_of_nonneg ((c.limit_box r l).2 y.1 y.2).1).trans_le
      ((c.limit_box r l).2 y.1 y.2).2
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
