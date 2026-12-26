/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTransportNeumann
public import PlasmaLean.Design.CircularMovingWeakDipole
public import PlasmaLean.Design.CircularMovingNeumannSeries

/-! # First variation of the exterior energy solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace





open CoilControl.Neumann

theorem weak_variation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g) :
    let D := (core i.R i.z)ᶜ
    ∃ b₁ : ShellL2 D, ∀ (A : X → ShellL2 D →L[ℝ] ShellL2 D) (b : X → ShellL2 D)
      (h : X), ContDiffAt ℝ 1 A 0 → ContDiffAt ℝ 1 b 0 → A 0 = 0 → b 0 = 0 →
      fderiv ℝ b 0 h = b₁ →
      let u := solve (neumannProjection D) A b
      ContDiffAt ℝ 1 u 0 ∧ u 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, ∀ v, v = neumannProjection D (b x + A x v) ↔ v = u x) ∧
      fderiv ℝ u 0 h ∈ gradientSpace D ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in D, ⟪fderiv ℝ u 0 h x,gradient φ x⟫) =
          SmoothBoundary.cell (along i.ω (i.fluxWeight*g) * (φ ∘ i.toTestFace.map)) := by
  intro D
  obtain ⟨C,cC,k,lift⟩ := i.transport_lift out axis cp cg pg
  have m := curl_L2 cC k D
  refine ⟨m.toLp _,?_⟩
  intro A b h ca cb za zb e u
  obtain ⟨cu,un,zu,du⟩ := solve_tangent (neumannProjection D) ca cb za zb
  have d : fderiv ℝ u 0 h = neumannProjection D (m.toLp _) := by
    unfold u
    rw [du.fderiv,ContinuousLinearMap.comp_apply,e]
  obtain ⟨mem,ev⟩ := (neumannProjection_iff m _).mp d
  exact ⟨cu,zu,un,mem,fun φ c k => (ev φ c k).trans (lift φ c)⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
