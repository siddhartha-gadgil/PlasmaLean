/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDevice

/-! # Motion contained in an arbitrary open part of the core -/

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
namespace Interior

variable {Ω D K : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

theorem side_restrict (h : Side D B) (o : IsOpen Ω) (i : Ω ⊆ D) : Side Ω B := by
  obtain ⟨U,op,j,c⟩ := h.ext
  exact ⟨h.cp.of_isClosed_subset isClosed_closure (closure_mono i),o.measurableSet,⟨U,op,
    (closure_mono i).trans j,c⟩,fun _ e => h.curl _ (i e),fun _ e => h.div _ (i e)⟩

theorem Cell.enlarge (h : Cell Ω B P μ p ρ γ I) (i : Ω ⊆ D) : Cell D B P μ p ρ γ I := by
  obtain ⟨U,K,r,k,b⟩ := h
  exact ⟨U,K,r.trans i,k,b⟩

theorem Cell.push_near (h : Cell Ω B P μ p ρ γ I) :
    ∃ U : Set Space, IsOpen U ∧ Ωᶜ ⊆ U ∧
      ∀ t ∈ I, EqOn (P t) id U ∧ (∀ F, EqOn (pushField (P t) F) F U) ∧
        EqOn (density (P t)) (fun _ => 1) U := by
  obtain ⟨_,K,r,k,_⟩ := h
  exact ⟨Kᶜ,k.cp.isClosed.isOpen_compl,compl_subset_compl.mpr (k.sub.trans r),
    fun _ a => ⟨k.fixed _ a,fun F _ e => k.push_outside a e F,
      fun _ e => k.density_outside a e⟩⟩

end Interior
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
