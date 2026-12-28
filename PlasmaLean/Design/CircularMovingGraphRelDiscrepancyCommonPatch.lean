/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonFamily

/-! # Common tube representatives for both annular comparison tests -/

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

theorem Family.patch (h : Family c r g W Y H₀ B V)
    (a : Consistent c r g W Y H₀ B V m f) (R : ℝ) :
    ∀ J : Set Space, IsCompact J → (∀ x ∈ J, |x 2| ≤ T+2) →
      ∃ (a₀ : Space) (R' Y : ℝ) (E : Spacetime → Values),
        Rotate.physical c J ⊆ ball a₀ R' ∧ Measurable E ∧ IntegrableOn E (window T a₀ R') ∧
        Tendsto (fun n => ∫ y in window T a₀ R', ‖V n y - E y‖)
          atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume.restrict (sectionSet T (Rotate.physical c J)), ‖E x‖ ≤ Y) ∧
        (∀ i, ∀ᵐ y ∂Comparison.zone T (Rotate.physical c J) (2*R), W i y.1 y.2 = m i (Rotate.change c y)) ∧
        (∀ᵐ x ∂volume.restrict (sectionSet T (Rotate.physical c J)),
          fieldGap c r E x = Packet.gap f (Rotate.point c x)) := by
  intro J k width
  have d : IsCompact (Rotate.physical c J) := (Rotate.position c).isCompact_preimage.mpr k
  obtain ⟨r₀,w⟩ := d.isBounded.subset_ball (0:Space)
  obtain ⟨U,p⟩ := h 0 r₀
  have s := (a _ _ _ p).smaller c r le_rfl w
  have l : ∀ᵐ x ∂region T (Rotate.physical c J), |c.axial x.snd| ≤ T+2 :=
    (ae_restrict_mem (section_meas T d.measurableSet)).mono fun x e =>
      width (Rotate.position c x.snd) e.2
  refine ⟨0,r₀,B,U,w,p.meas,p.finite,p.limit,?_,?_,?_⟩
  · exact ae_mono (Measure.restrict_mono (show sectionSet T (Rotate.physical c J) ⊆
      window T 0 r₀ from fun _ e => ⟨e.1,w e.2⟩) le_rfl) p.bd
  · intro i
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae l,s.phase i (2*R)] with y hy eq
    exact eq hy
  filter_upwards [l,s.field] with x hx eq
  exact eq hx

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
