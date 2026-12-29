/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonObservation

/-! # Absolute and same-side bounds for the advected plasma state -/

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

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {s : ℝ} {x y : Space}

theorem Both.bound (h : Both w P s C) (m : x ∈ Plasma w) :
    ‖transported w (P s) (P s x)‖ ≤ C := by
  by_cases n : x ∈ Inner w
  · rw [transported_one n,Prod.norm_def]
    exact max_le (h.one.field x (subset_closure n)) (h.one.pressure x (subset_closure n))
  have i : x ∈ Plasma w \ Inner w := ⟨m,n⟩
  rw [transported_two i,Prod.norm_def]
  exact max_le (h.two.field x (subset_closure i)) (h.two.pressure x (subset_closure i))

theorem Both.same (h : Both w P s C) (m : x ∈ Plasma w) (n : P s x ∈ Plasma w)
    (u : x ∈ Inner w ↔ P s x ∈ Inner w) :
    ‖variation w (P s) (P s x)‖ ≤ C * |s| := by
  rw [variation,indicator_of_mem n,Pi.sub_apply]
  by_cases z : x ∈ Inner w
  · rw [transported_one z,equilibrium_one (u.mp z),Prod.norm_def]
    exact max_le (h.one.field_error x (subset_closure z)) (h.one.pressure_error x (subset_closure z))
  have i : x ∈ Plasma w \ Inner w := ⟨m,z⟩
  have j : P s x ∈ Plasma w \ Inner w := ⟨n,mt u.mpr z⟩
  rw [transported_two i,equilibrium_two j,Prod.norm_def]
  exact max_le (h.two.field_error x (subset_closure i)) (h.two.pressure_error x (subset_closure i))

theorem source_mem {Φ : Space ≃ₜ Space} (d : EqOn Φ id (Plasma w)ᶜ)
    (m : y ∈ Plasma w) : Φ.symm y ∈ Plasma w := by
  by_contra z
  have u : y = Φ.symm y := (Φ.apply_symm_apply y).symm.trans (d z)
  exact z (u ▸ m)

theorem Both.variation_bound (h : Both w P s C) (p : 0 ≤ C) (a : Both w P 0 C)
    (e : P 0 = Homeomorph.refl _) (d : EqOn (P s) id (Plasma w)ᶜ) (y : Space) :
    ‖variation w (P s) y‖ ≤ 2*C := by
  by_cases m : y ∈ Plasma w
  · have i := h.bound (source_mem d m)
    rw [Homeomorph.apply_symm_apply] at i
    have j := a.bound m
    rw [transported_zero e,e] at j
    rw [variation,indicator_of_mem m,Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add i j)
  rw [variation,indicator_of_notMem m,norm_zero]
  positivity

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
