/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCoveredShellEndpoints

/-! # Uniform clearance and arbitrarily small slope of the physical wall -/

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

theorem CurvedFace.clearance (i : CurvedFace) {b : Label} {d : ℝ} (hb : Height b d) :
    ∃ m : ℝ, 0 < m ∧ ∀ q, m ≤ b q := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p,hp,_⟩ := i.tube_cell 0 0
  obtain ⟨x,_,lo⟩ := cp.exists_isMinOn ⟨p,hp⟩ hb.reg.continuous.continuousOn
  refine ⟨b x,(hb.small x).1,fun q => ?_⟩
  obtain ⟨u,hu,e⟩ := i.tube_cell 0 q
  have eq : i.toTestFace.map u = i.toTestFace.map q := by simpa [tube,ray] using e
  rw [← i.descends hb.px hb.py u q eq]
  exact lo hu

theorem CoveredShells.clearance {i : CurvedFace} {U V : Set Space} {Y : Space → Space}
    (walls : CoveredShells i U Y) (op : IsOpen V) (sub : range i.toTestFace.map ⊆ V)
    (inc : V ⊆ U) {ε : ℝ} (pe : 0 < ε) :
    ∃ (R z : ℝ → ℝ → ℝ) (α : ℝ) (b : Label) (m : ℝ), Irrational α ∧
      (∀ L : ℝ, 0 < L → FieldTorus (L • i.Y) R z α) ∧
      WallShell i.toClockFace V R z ∧ Height b ε ∧ (∀ q, ‖fderiv ℝ b q‖ < ε) ∧
      range (torusMap R z) = range (fun q => i.tube (b q,q)) ∧
      0 < m ∧ ∀ q, m ≤ b q ∧ ∀ r ∈ Icc 0 m,
        i.tube (r,q) ∈ closure (core R z) \ core i.R i.z := by
  obtain ⟨R,z,α,irr,_,tor,_,_,_,_,wall,_,b,hb,slope,eq,img,_⟩ := walls V op sub inc ε pe
  obtain ⟨m,pm,lo⟩ := i.clearance hb
  refine ⟨R,z,α,b,m,irr,tor,wall,hb,slope,eq,pm,fun q => ⟨lo q,fun r hr => ?_⟩⟩
  rw [← img,i.stretch_image hb]
  exact ⟨q,r,⟨hr.1,hr.2.trans (lo q)⟩,rfl⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
