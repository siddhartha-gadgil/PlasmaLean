/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSheetTensor
public import PlasmaLean.Design.CircularMovingSurfaceCurrent
public import PlasmaLean.Design.CircularStackSheetGauss

/-! # The magnetic field of a terminating current sheet -/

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

variable (i : CurvedFace)

/-- The normal points into the core. The vacuum field on the outside is zero. -/
def terminatingCurrent (B : Space → Space) (q : Plane) :=
  i.area q • cross (i.N q) (B (i.toTestFace.map q))

def terminatingField (B : Space → Space) := i.surfaceCurrent (i.terminatingCurrent B)

theorem terminating_vacuum {Ω : Set Space} {B : Space → Space}
    (vac : VacuumField Ω B) (sub : range i.toTestFace.map ⊆ Ω) :
    VacuumField (range i.toTestFace.map)ᶜ (i.terminatingField B) ∧
    ∃ R C : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ (range i.toTestFace.map)ᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖i.terminatingField B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := by
  have cb : Continuous (B ∘ i.toTestFace.map) :=
    vac.contDiffOn.continuousOn.comp_continuous i.ak.continuous (fun q => sub (mem_range_self q))
  have cj : Continuous (i.terminatingCurrent B) :=
    (jac_cont i.toClockFace).smul ((crossBilinear.continuous.comp i.cn).clm_apply cb)
  have desc (p q) (h : i.toTestFace.map p = i.toTestFace.map q) :
      i.terminatingCurrent B p = i.terminatingCurrent B q := by
    obtain ⟨m,n,rfl⟩ := i.emb.injective p q h
    have per (t) : i.toTestFace.map (t+(2*π*m,2*π*n)) = i.toTestFace.map t :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ t m n
    simp only [terminatingCurrent,area,jac_per per,i.per _ per,per]
  exact ⟨i.surface_vacuum cj desc (fun _ c _ => sheet_divergence i vac sub (c.of_le (by simp))),
    i.surface_decay cj desc (fun _ c _ => sheet_divergence i vac sub (c.of_le (by simp)))⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
