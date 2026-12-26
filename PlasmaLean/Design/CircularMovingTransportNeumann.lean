/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTransportLift
public import PlasmaLean.Design.CircularMovingWeakNeumann

/-! # The exterior weak Neumann solution for a moving plasma face -/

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




theorem transport_neumann (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g) :
    let D := (core i.R i.z)ᶜ
    ∃! v : ShellL2 D, v ∈ gradientSpace D ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, ⟪v x,gradient φ x⟫) =
        SmoothBoundary.cell (along i.ω (i.fluxWeight*g) * (φ ∘ i.toTestFace.map)) := by
  intro D
  obtain ⟨A,ca,k,lift⟩ := i.transport_lift out axis cp cg pg
  obtain ⟨v,mv,_,ev,uniq⟩ := weak_neumann (curl_L2 ca k D)
  exact ⟨v,⟨mv,fun φ c h => (ev φ c h).trans (lift φ c)⟩,
    fun w hw => uniq w hw.1 fun φ c h => (hw.2 φ c h).trans (lift φ c).symm⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
