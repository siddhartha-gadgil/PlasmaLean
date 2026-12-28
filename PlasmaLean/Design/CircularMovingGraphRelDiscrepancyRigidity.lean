/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubePrefix
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketVanish
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCone

/-! # Conditional rigidity from the physical tube comparisons and signed light identities -/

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

variable {S A H₀ : ℝ}

/-- All constants in the two inputs can differ.  The cone estimate
only needs them to be finite and common to the compact test domains. -/
theorem Across.vanish (a : Across c r R K m f) (q : Packet.Discrepancy T L C m)
    (pr : 0 < R) (l : L < R) (wf : f.Wedge T)
    (p : 0 ≤ K) (b : 0 ≤ S) (tr : Multiplier.Translations r α S)
    (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → angle i s = α i / s^3)
    (sg : Sample.Singular A angle) (ph : 0 ≤ H₀)
    (ray : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Rays.Witness t A masses (charges e) angle α c
        (Packet.ordinary q) f (Packet.activeSingular q α) H₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      Packet.gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ v, m i (t,x,v) = 0 := by
  obtain ⟨v⟩ := Packet.Family.exists_family r R law
  obtain ⟨base,mixed⟩ := a.inputs c r q v pr l
  have off (i) (h : α i ≤ 0) (s : ℝ) (hs : 0 < s) : angle i s = 0 := by
    rw [law i s hs,le_antisymm h (pos i),zero_div]
  obtain ⟨_,_,bound⟩ := Rays.m25 masses_pos (charges e) sg off ph ray
  exact Packet.vanish_of_inputs q v l pr le_rfl wf b tr p base mixed bound

theorem point_preserves (T : ℝ) (k : IsCompact D) :
    MeasurePreserving (point c) (volume.restrict (sectionSet T (physical c D)))
      ((volume.restrict (Icc 0 T)).prod (volume.restrict D)) := by
  have m : MeasurePreserving (position c) volume volume :=
    c.O.measurePreserving.comp (measurePreserving_sub_right volume c.origin)
  have n := (WithLp.volume_preserving_ofLp ℝ Space).restrict_preimage
    ((measurableSet_Ioo (a:=0) (b:=T)).prod (k.measurableSet.preimage m.measurable))
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc] at n
  exact ((MeasurePreserving.id _).prod (m.restrict_preimage k.measurableSet)).comp n

theorem Tube.zero (a : Tube c r D R K U M m f) (q : Packet.Discrepancy T L C m)
    (z : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      Packet.gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ v, m i (t,x,v) = 0) :
    (∀ᵐ x ∂volume.restrict (sectionSet T (physical c D)), fieldGap c r U x = 0) ∧
    ∀ i, ∀ᵐ y ∂zone T (physical c D) (2*R), M i y = 0 := by
  constructor
  · have t : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) T)).prod (volume.restrict D),
        Packet.gap f y = 0 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        (Packet.gap_meas f) measurable_const)).mpr
        (z.mono fun _ ht => ae_restrict_of_ae (ht.mono fun _ h => h.1))
    filter_upwards [a.field,(point_preserves c T a.compact).quasiMeasurePreserving.ae t]
      with x h b
    exact h.trans b
  intro i
  have s := (preserves c T a.compact.measurableSet).quasiMeasurePreserving.ae
    (Packet.vanish_region q D z)
  have d := a.phase i
  rw [zone,← section_restrict measurableSet_closedBall (subset_univ _)] at d ⊢
  filter_upwards [d,ae_restrict_of_ae s] with y g j
  exact g.trans (j.2 i)

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
