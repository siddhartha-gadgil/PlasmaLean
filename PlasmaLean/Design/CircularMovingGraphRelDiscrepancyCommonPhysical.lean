/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonVanish

/-! # Returning the zero discrepancies to physical spacetime -/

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

open Rel.Transfer Column.Change
variable {V : ℕ → Spacetime → Values} {Q : LineSlots} {G : SpaceSlots}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {a : ℕ → Space} {s : Sensors}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {I : Species.Phase → ℝ} {K C₀ : ℝ}


def Vanishing (T : ℝ) (m : Fin 6 → Remove.Domain → ℝ) (f : Cone.Box) :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
    Packet.gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ v, m i (t,x,v) = 0

theorem physical_zero (p : Packet.Discrepancy T L C m) (k : IsCompact A)
    (z : Vanishing T m f) : (∀ᵐ y ∂region T A, lift c f y = 0) ∧
    ∀ i, ∀ᵐ y ∂phaseMeasure T L A, pulled c m i y = 0 := by
  let J := Rotate.position c '' A
  have kj : IsCompact J := k.image (Rotate.position c).continuous
  have eq : Rotate.physical c J = A :=
    Set.preimage_image_eq _ (Rotate.position c).injective
  rw [← eq]
  constructor
  · have t : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) T)).prod (volume.restrict J),
        Packet.gap f y = 0 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        (Packet.gap_meas f) measurable_const)).mpr
        (z.mono fun _ ht => ae_restrict_of_ae (ht.mono fun _ h => h.1))
    exact (point_preserves c T kj).quasiMeasurePreserving.ae t
  intro i
  have s := (Rotate.preserves c T kj.measurableSet).quasiMeasurePreserving.ae
    (Packet.vanish_region p J z)
  change ∀ᵐ y ∂sectionMeasure T (Rotate.physical c J) (closedBall 0 L), pulled c m i y = 0
  rw [← section_restrict measurableSet_closedBall (subset_univ _)]
  exact ae_restrict_of_ae (s.mono fun y hp => hp.2 i)

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
