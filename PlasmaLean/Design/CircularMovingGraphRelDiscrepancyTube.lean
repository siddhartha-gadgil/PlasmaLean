/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyAbsolute
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRotateStage
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketInput

/-! # From the physical comparison to the rotated phase tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Rotate

open Column Column.Change Column.Sheet Wedge Wedge.Remove Planar
open Rel.Kernel Rel.Kernel.Local.Reaction Translate
open Discrepancy.Comparison (zone form adjointLimit Absolute)

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {ρ ε K J R C : ℝ} {D : Set Space} {ψ : ℝ × Space → ℝ}
    {W : Fin 6 → ℝ → ℝ} {φ : Weight} {f : Cone.Box}
    {U : Spacetime → Transport.Values} {M : Fin 6 → XP → ℝ}
    {m : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

def point (x : Spacetime) := (x.fst,position c x.snd)

theorem point_cont : Continuous (point c) :=
  (WithLp.continuous_fst ..).prodMk ((position c).continuous.comp (WithLp.continuous_snd ..))

theorem frame_location (y : XP) :
    Wedge.Remove.location (change c y) = point c y.1 := rfl

theorem momentum_norm (y : XP) : ‖(change c y).2.2‖ = ‖y.2‖ :=
  c.O.norm_map y.2

def rescale (J : ℝ) (ψ : ℝ × Space → ℝ) (x : Spacetime) := J * ψ (point c x)

/-- The observation box may depend on the compact spatial support.
The measurable profiles agree in the box only up to a null set. -/
structure Tube (D : Set Space) (R K : ℝ) (U : Spacetime → Transport.Values)
    (M : Fin 6 → XP → ℝ) (m : Fin 6 → Domain → ℝ) (f : Cone.Box) : Prop where
  compact : IsCompact D
  cap : L ≤ 2*R
  measurable : ∀ i, Measurable (M i)
  phase : ∀ i, ∀ᵐ y ∂zone T (physical c D) (2*R), M i y = m i (change c y)
  field : ∀ᵐ x ∂volume.restrict (sectionSet T (physical c D)),
    fieldGap c r U x = Packet.gap f (point c x)
  dual : ∀ {φ : Weight}, Discrepancy.Comparison.Local T (physical c D) (2*R) φ → ∀ i,
    Integrable (adjointLimit masses (charges e) angle U φ i) (zone T (physical c D) (2*R))
  absolute : Absolute c r T (physical c D) (2*R) K U M

variable (a : Tube c r D R K U M m f)
include a

theorem Tube.integrable (j : ℝ) (h : Continuous ψ) :
    Integrable (rescale c j ψ) (volume.restrict (sectionSet T (physical c D))) := by
  have t : Continuous (rescale c j ψ) := continuous_const.mul (h.comp (point_cont c))
  obtain ⟨E,o,m⟩ := Discrepancy.Comparison.section_box T
    ((position c).isCompact_preimage.mpr a.compact)
  exact (t.continuousOn.integrableOn_compact o).mono_set m

theorem Tube.envelope (b : Wedge.Remove.Annular (ψ:=ψ) R ρ φ) (p : 0 < ρ) (j : 0 ≤ J)
    (h : Continuous ψ) (n : ∀ x, 0 ≤ ψ x)
    (top : ∀ t ≥ T, ∀ x, ψ (t,x) = 0)
    (off : ∀ t x, ψ (t,x) ≠ 0 → x ∈ D)
    (w : ∀ i, Variation.Weight ε (W i)) (pe : 0 < ε) (le : ε ≤ 1)
    (upper : ∀ i z, φ i z ≤ J * ψ (Wedge.Remove.location z) * W i ‖z.2.2‖) :
    Discrepancy.Comparison.Envelope T (physical c D) (2*R) ε (pull c φ) (rescale c J ψ) W := by
  refine ⟨annular c b p a.compact top off,a.integrable c r J h,
    ae_of_all _ fun _ => mul_nonneg j (n _),w,pe,le,?_⟩
  intro i
  filter_upwards with y
  have b' := upper i (change c y)
  rw [momentum_norm,frame_location] at b'
  exact b'

theorem Tube.local_bound (q : Packet.Discrepancy T L C m) (i : Fin 6) :
    ∀ᵐ y ∂zone T (physical c D) (2*R), M i y ∈ Icc 0 C ∧
      (M i y ≠ 0 → ‖y.2‖ ≤ L) := by
  have k := (position c).isCompact_preimage.mpr a.compact
  filter_upwards [a.phase i,Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (section_meas T k.measurableSet))] with y h v
  have j : (change c y).1 ∈ Ioc 0 T := ⟨v.1.1,v.1.2.le⟩
  rw [h]
  exact ⟨q.bound i _ j,fun l => (momentum_norm c y).symm.trans_le (q.support i _ j l).2⟩

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
