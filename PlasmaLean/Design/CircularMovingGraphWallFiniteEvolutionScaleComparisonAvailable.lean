/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonDefect

/-! # A fixed interval of physical speeds at every large length -/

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

/-- Choose an interval of reference velocities before the device size.
The physical displacement at a given reference label is independent
of the length. The energy ceiling is in units of the cube of the length. -/
def Available (w : Device τ b) (D : Set Space) (ρ σ T ε η C u L : ℝ) :=
  0 < L ∧ ∀ k ∈ Icc (-u) u, k ≠ 0 → ∃ P,
    Box w D ρ σ L (L*T) (L^3*ε) ((1+L)*η) k C P ∧
    ∀ t ∈ Icc (0:ℝ) 10, ∀ x ∈ closure D, P t (L • x) - L • x = (k*t) • x

theorem displacement {x : Space} (d : Window w D) (h : Box w D ρ σ L T ε η k C P)
    (ht : t ∈ Icc (0:ℝ) 10) (hx : x ∈ closure D) :
    P t (L • x) - L • x = (k*t) • x := by
  have p := h.1.length
  have inc : L • x ∈ Dilation.back L ⁻¹' core w.v.R w.v.z := by
    rw [mem_preimage,Dilation.back,inv_smul_smul₀ p.ne']
    exact d.cover hx
  rw [(h.1.dilation _ ⟨ht.1,ht.2.trans h.2.1⟩ _ (subset_closure inc)).1,Homology.a,
    add_smul,one_smul,add_sub_cancel_left,smul_smul,mul_right_comm,div_mul_cancel₀ _ p.ne']

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
