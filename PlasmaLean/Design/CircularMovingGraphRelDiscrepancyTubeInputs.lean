/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubeMixed

/-! # Both cone inputs on arbitrary normal and tangential supports -/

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

/-- The actual field and discrepancy representatives may vary with
the box. Only their planar versions and the reaction constant are shared. -/
def Across (R K : ℝ) (m : Fin 6 → Domain → ℝ) (f : Cone.Box) :=
  ∀ D : Set Space, IsCompact D → (∀ x ∈ D, |x 2| ≤ T+2) →
    ∃ U M, Tube c r D R K U M m f

variable {θ ξ σ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

theorem narrow (t : Cone.NormalTest T σ) (χ : Cone.Tangent → ℝ) :
    ∀ x ∈ tsupport (Packet.spatial σ χ), |x 2| ≤ T+2 := by
  have z : Continuous (fun x : Space => |x 2|) :=
    (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.abs
  have h : tsupport (Packet.spatial σ χ) ⊆ {x | |x 2| ≤ T+2} := by
    apply closure_minimal _ (isClosed_le z continuous_const)
    intro x u
    exact le_of_not_gt (fun l => left_ne_zero_of_mul u (t.2.2.2.2 _ l.le))
  exact fun _ k => h k

theorem tube_end (j : Packet.TimeTest T θ ξ) (σ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) :
    ∀ t ≥ T, ∀ x, Packet.tube θ σ χ (t,x) = 0 := by
  obtain ⟨_,l,b⟩ := Packet.tube_terminal j σ χ
  exact fun _ h x => b (_,x) (l.le.trans h)

theorem tube_off (θ σ : ℝ → ℝ) (χ : Cone.Tangent → ℝ) :
    ∀ t x, Packet.tube θ σ χ (t,x) ≠ 0 → x ∈ tsupport (Packet.spatial σ χ) :=
  fun _ _ h => subset_tsupport _ (right_ne_zero_of_mul h)

theorem Across.inputs (a : Across c r R K m f) (q : Packet.Discrepancy T L C m)
    (v : Packet.Family r α R) (pr : 0 < R) (l : L < R) :
    Packet.BaseInput r f m R K ∧ Packet.MixedInput v f m R K := by
  constructor
  · intro σ χ t u θ ξ j
    have k := (Packet.spatial_compact t u).isCompact
    obtain ⟨U,M,b⟩ := a _ k (narrow t χ)
    refine ⟨_,k,Subset.rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ρ p h
    exact b.base c r q pr l h p (Packet.tube_smooth j t u) (Packet.tube_compact j t u)
      (Packet.tube_nonneg j t u) (tube_end j σ χ) (tube_off θ σ χ)
  intro n σ χ t u θ ξ j
  have k := (Packet.spatial_compact t u).isCompact
  obtain ⟨U,M,b⟩ := a _ k (narrow t χ)
  filter_upwards [self_mem_nhdsWithin] with γ y z
  refine ⟨_,k,Subset.rfl,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ρ p h
  exact b.mixed c r q v n y z pr l h p (Packet.tube_smooth j t u) (Packet.tube_compact j t u)
    (Packet.tube_nonneg j t u) (tube_end j σ χ) (tube_off θ σ χ)

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
