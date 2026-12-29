/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorActive

/-! # Active motions at a fixed reference density and magnetic transform -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

open WallPath WallPath.Nonlinear WallPath.Nonlinear.Evolution
open Evolution.Interior Material

namespace Device

variable {τ b : ℝ} (d : Device τ b) {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {ρ γ : ℝ}

theorem active (pr : 0 < ρ) (pg : 1 < γ) {ε : ℝ} (pe : 0 < ε) :
    ∃ T > (0:ℝ), ∃ r > 0, ball (circle 0) r ⊆ core d.pair.R d.pair.z ∧
    ∃ e > 0, ∃ P, d.Active (circle 0) ρ γ T r e ε P := by
  obtain ⟨T,t,r,p,h,e,q,P,f⟩ := d.active_family d.pair_axis pr pg pe
  have a := f T t
  rw [div_self t.ne',one_pow,div_one] at a
  exact ⟨T,t,r,p,h,e,q,_,a⟩

theorem active_for {S ε : ℝ} (pS : 0 < S) (pg : 1 < γ) (pe : 0 < ε) :
    ∃ ρ > (0:ℝ), ∃ r > 0, ball (circle 0) r ⊆ core d.pair.R d.pair.z ∧
    ∃ e > 0, ∃ P, d.Active (circle 0) ρ γ S r e ε P := by
  obtain ⟨T,t,r,p,h,e,q,P,f⟩ := d.active_family d.pair_axis one_pos pg pe
  exact ⟨_,div_pos one_pos (sq_pos_of_pos (div_pos t pS)),r,p,h,e,q,_,f S pS⟩

end Device
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
