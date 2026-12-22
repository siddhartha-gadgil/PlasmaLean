/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFreeFlux
public import PlasmaLean.Design.CircularWallRegionField

/-! # The three closed-test identities with common interface speeds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData

def StackFlux (j i : CurvedFace) (U : Set Space) (L : ℝ) :=
  let D₁ := core j.R j.z
  let D₂ := core i.R i.z \ D₁
  let X := L • j.X
  let Y := L • i.X
  let Z := L • i.Y
  ∀ (A c : ℝ → ℝ → ℝ) (V : Set Space) (α : ℝ), IsOpen V → V ⊆ U →
    WallShell i.toClockFace V A c → EmbeddedTorus A c →
    Disjoint (range (torusMap A c)) (closure (core i.R i.z)) → FieldTorus Z A c α →
    let D := closure (core A c) \ core i.R i.z
    ∀ (Ψ Χ Φ : ℝ → Space ≃ₜ Space), SmoothPath Ψ → SmoothPath Χ → SmoothPath Φ →
      (∀ᶠ s in 𝓝[≠] (0:ℝ),
        Φ s '' range (torusMap A c) = range (torusMap A c)) →
      j.normalSpeed Ψ = j.normalSpeed Χ → i.normalSpeed Χ = i.normalSpeed Φ →
      ∀ b v : ShellL2 D, ⇑b =ᵐ[volume.restrict D] referenceRate Φ Z → ShellProjection D b v →
      (∀ F, ClosedTest (closure D₁) F →
        (∫ x in D₁, inner ℝ (deriv (fun t => fieldPath Ψ X t x) 0) (F x)) =
          -j.surfaceRate Ψ (fun x => inner ℝ (X x) (F x))) ∧
      (∀ F, ClosedTest (closure D₂) F →
        (∫ x in D₂, inner ℝ (deriv (fun t => fieldPath Χ Y t x) 0) (F x)) =
          j.surfaceRate Ψ (fun x => inner ℝ (Y x) (F x)) -
          i.surfaceRate Χ (fun x => inner ℝ (Y x) (F x))) ∧
      (∀ F, ClosedTest D F → (∫ x in D, inner ℝ (v x) (F x)) =
          i.surfaceRate Χ (fun x => inner ℝ (Z x) (F x)))

theorem stack_flux {j i : CurvedFace} {U : Set Space} {L : ℝ}
    (oj : j.Outward (core j.R j.z)) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core j.R j.z) (nest : closure (core j.R j.z) ⊆ core i.R i.z)
    (a : RegionField (core j.R j.z) (L • j.X))
    (b : RegionField (core i.R i.z \ core j.R j.z) (L • i.X))
    (vac : VacuumField U (L • i.Y)) : StackFlux j i U L := by
  obtain ⟨ca,na,_,va,sa⟩ := a
  obtain ⟨cb,nb,_,vb,sb⟩ := b
  intro A c V α op sub wall emb dis tor D Ψ Χ Φ h k m fix ej ei b v rate proj
  refine ⟨j.core_flux h oj axis ca va sa na,?_,?_⟩
  · intro F test
    rw [j.middle_flux i k oj oi axis nest cb vb sb nb F test]
    unfold CurvedFace.surfaceRate
    rw [ej]
  · intro F test
    have tan : TangentTrace i.R i.z (L • i.Y) := fun q =>
      ⟨L • i.V q,by rw [map_smul]; exact congrArg (L • ·) (i.components.2 q)⟩
    have cp : IsCompact D := i.compact_shell wall
    have no : NoThrough D D (L • i.Y) := by
      have weak := i.reference_div oi wall emb dis (vac.mono op sub) tan (field_tangent tor emb)
      have t := local_noThrough cp.closure cp.measurableSet weak
      rwa [cp.isClosed.closure_eq] at t
    rw [i.vacuum_flux_free oi (nest (subset_closure axis)) wall vac (wall.shell.trans sub)
      no rate proj test m fix]
    unfold CurvedFace.surfaceRate
    rw [ei]

end Persist

end PlasmaLean.Circular.Construction.Flow
