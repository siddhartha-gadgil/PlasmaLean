/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonFit

/-! # A common representative on all bounded observation windows -/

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

variable {V : ℕ → Spacetime → Values}

structure Observed (g W : SpaceSlots) (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space)
    (B : ℝ) (V : ℕ → Spacetime → Values) (b : Space) (ρ : ℝ) (U : Spacetime → Values) : Prop where
  field : Lab.FieldOn T L e g Y H₀ b ρ U
  meas : Measurable U
  finite : IntegrableOn U (window T b ρ)
  bd : ∀ᵐ y ∂volume.restrict (window T b ρ), ‖U y‖ ≤ B
  limit : Tendsto (fun n => ∫ y in window T b ρ, ‖V n y - U y‖) atTop (𝓝 0)
  outside : ∀ᵐ y : Spacetime, y.fst ∈ Ioo 0 T ∧ y.snd ∈ ball b ρ ∧
      y.fst < |c.axial y.snd| ∧ |c.axial y.snd| < Z-y.fst →
    fieldGap c r U y = 0 ∧ ∀ i, ∀ᵐ p ∂Average.ν L, W i y p = 0

theorem Observed.quiet (j : Observed c r g W Y H₀ B V b ρ U) (z : 2*T+2 ≤ Z) :
    Quiet c r T (ball b ρ) U W := by
  filter_upwards [ae_restrict_of_ae j.outside,ae_restrict_mem (section_meas T measurableSet_ball)]
    with x h p l a
  exact h ⟨p.1,p.2,l,by linarith [p.1.2]⟩

def Family (g W : SpaceSlots) (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space)
    (B : ℝ) (V : ℕ → Spacetime → Values) :=
  ∀ b ρ, ∃ U, Observed c r g W Y H₀ B V b ρ U

def Consistent (g W : SpaceSlots) (Y : Space → MaxwellGroup.Fiber) (H₀ : Space → Space)
    (B : ℝ) (V : ℕ → Spacetime → Values) (m : Fin 6 → Remove.Domain → ℝ) (f : Cone.Box) :=
  ∀ b ρ U, Observed c r g W Y H₀ B V b ρ U → Fits c r T (ball b ρ) U W m f

theorem Family.choose (a : Family c r g W Y H₀ B V) (z : 2*T+2 ≤ Z)
    (w : ∀ i, LimitBox C (W i)) (o : ∀ i x p, p ∉ closedBall (0:Space) L → W i x p = 0) :
    ∃ f : Cone.Box, f.Wedge T ∧ Consistent c r g W Y H₀ B V (interiorPhase c W) f := by
  obtain ⟨E,m,j⟩ := glue (T:=T) (L:=L) (e:=e) (g:=g) (Y:=Y) (H₀:=H₀) (fun n => by
    obtain ⟨U,q⟩ := a 0 n
    exact ⟨U,q.meas,q.field⟩)
  exact ⟨_,wedge c r B m,fun b ρ U q => fitted c r m (j q.meas q.field)
    measurableSet_ball q.bd (q.quiet c r z) w o⟩

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
