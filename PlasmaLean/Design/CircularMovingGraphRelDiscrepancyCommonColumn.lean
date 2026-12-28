/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPhysical

/-! # Identification throughout a finite column, including the exterior -/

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


theorem Observed.zero (j : Observed c r g W Y H₀ B V b ρ U)
    (p : Packet.Discrepancy T L C m) (fit : Consistent c r g W Y H₀ B V m f)
    (me : ∀ i, Measurable (Function.uncurry (W i)))
    (z : Vanishing T m f) (k : IsCompact A) (sub : A ⊆ ball b ρ)
    (inside : ∀ x ∈ A, |c.axial x| + T ≤ Z) :
    (∀ᵐ y ∂region T A, fieldGap c r U y = 0) ∧
    ∀ i, ∀ᵐ y ∂phaseMeasure T L A, W i y.1 y.2 = 0 := by
  have d := (fit b ρ U j).smaller c r le_rfl sub
  obtain ⟨a,q⟩ := physical_zero c p k z
  have ext : ∀ᵐ y ∂region T A, T+2 < |c.axial y.snd| →
      fieldGap c r U y = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, W i y p = 0 := by
    filter_upwards [ae_restrict_of_ae j.outside,ae_restrict_mem (section_meas T k.measurableSet)]
      with y h hy he
    exact h ⟨hy.1,sub hy.2,by linarith [hy.1.2],by linarith [inside y.snd hy.2,hy.1.2]⟩
  constructor
  · filter_upwards [a,d.field,ext] with y hy b₁ b₂
    rcases le_or_gt |c.axial y.snd| (T+2) with h|h
    · exact (b₁ h).trans hy
    exact (b₂ h).1
  intro i
  apply (Measure.ae_prod_iff_ae_ae (μ:=region T A) (ν:=Average.ν L)
    (measurableSet_eq_fun (me i) measurable_const)).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod (q i),Measure.ae_ae_of_ae_prod (d.phase i L),ext]
    with y hy b₁ b₂
  rcases le_or_gt |c.axial y.snd| (T+2) with h|h
  · filter_upwards [hy,b₁] with p hp hx
    exact (hx h).trans hp
  exact (b₂ h).2 i

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
