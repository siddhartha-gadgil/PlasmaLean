/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedSignal

/-! # The signed light-probe input for the realized sheet solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction
variable (c : Coordinates) {t T R L e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots}

theorem planar_pair_int (h : IsCompact A) (lt : t ≤ T) (lr : L ≤ R)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    {ψ : ℝ × Space → ℝ} {j : Species.Momentum → ℝ}
    (hj : Kinetic.Probe j) (s : ContDiff ℝ 2 ψ) (k : HasCompactSupport ψ) (i : Fin 6) :
    Integrable (pair c e angle (signalE r) (signalB r)
      (Change.density L (linePhase r.b r.g)) Q ψ j i) (phaseMeasure t R A) := by
  have ie := raised_int c h lt (signal_meas r).1 fun a b z => (signal_bound r a b z).1
  have ib := raised_int c h lt (signal_meas r).2 fun a b z => (signal_bound r a b z).2
  have bf (i : Fin 6) (y : XP) : ‖slots (c.phase r) i y‖ ≤ r.C :=
    (Real.norm_of_nonneg ((c.limit_box r i).2 y.1 y.2).1).trans_le
      ((c.limit_box r i).2 y.1 y.2).2
  have mf (i : Fin 6) : Measurable (slots (c.phase r) i) := (c.limit_box r i).1
  have g := kicks_int (charges e) (R:=R) ie ib mf (fun i => ae_of_all _ (bf i))
  refine equation_int (Q:=slots (c.source Q)) h r.sing lr mf bf
    (fun i y => c.phase_off r i y.1 y.2) ?_ g hj s k i
  intro j
  have : IsFiniteMeasure (region t A) := Comparison.section_finite t h
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  obtain ⟨N,_,b⟩ := src.bound
  exact Integrable.of_bound (c.source_meas r src j).aestronglyMeasurable N
    (ae_of_all _ fun y => b j (c.normalPoint y.1) (c.O y.2))

/-- Full physical planar comparison in the original frame, including the
velocity derivative, the singular angular part and the physical source. -/
theorem planar_law (h : IsCompact A) (lt : t ∈ Ioo 0 T) (lr : L ≤ R)
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (off : ∀ i z p, p ∉ closedBall (0:Space) R → Q i z p = 0) (χ : Space → ℝ) :
    TensorLaw t R A masses angle (slots (c.phase r)) (slots (c.source Q))
      (kicks masses (charges e) (raisedField c (signalE r)) (raisedField c (signalB r))
        (slots (c.phase r))) χ (fun x => rotate c.O (lineLaunch l r₀ Z (c.axial x))) := by
  intro j hj ψ s k v d'
  have u := planar_pair_int c r h lt.2.le lr src hj s k
  have a : ContDiff ℝ 1 ψ := s.of_le (by norm_num)
  refine ⟨u,?_⟩
  exact (pair_sum c h hj a k (fun z b e => (d' z b e).1) u).trans
    (lower_identity c r.solution.bounds lt.2.le src lr off r.sing
      (signal_prefix r lt) hj a k v)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
