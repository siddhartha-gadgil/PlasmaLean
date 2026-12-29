/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGreen

/-! # True row divergence and boundary load in any single phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Q Y v : Space → Space} {d : Space → ℝ}
    {μ τ ρ : ℝ} {x : Space}

/-- Local L² stress, lower-order term and divergence, with the given spatial
residual as the normal traction functional. -/
def Physical (D : Set Space) (B Q : Space → Space) (d : Space → ℝ)
    (v : Space → Space) (μ τ ρ : ℝ) (G : (Space → Space) → ℝ) : Prop :=
  MemLp (pressure B Q d μ τ) 2 (volume.restrict D) ∧
  MemLp (body B Q μ) 2 (volume.restrict D) ∧
  RowDiv D (row B Q d μ τ) (source B Q v μ ρ) ∧
  ∀ Y, ContDiff ℝ 1 Y → flux D (row B Q d μ τ) (source B Q v μ ρ) Y = G Y

/-- The two plasma regions have nonzero mass terms and compressional pressure. -/
theorem physical_plasma (s : WallPath.Side D B)
    {Q v : ShellL2 D} {d : L2box D ℝ} {p γ : ℝ}
    (weak : ∀ Y, ContDiff ℝ 1 Y → tsupport Y ⊆ interior D →
      plasma D B Q d v μ γ p ρ Y = 0) :
    Physical D B Q d v μ (γ*p) ρ (plasma D B Q d v μ γ p ρ) := by
  have a (Y) (c : ContDiff ℝ 1 Y) :
      flux D (row B Q d μ (γ*p)) (source B Q v μ ρ) Y = plasma D B Q d v μ γ p ρ Y :=
    (green_formula s c (Lp.memLp Q) (Lp.memLp d) (Lp.memLp v)).2
  exact ⟨pressure_mem s (Lp.memLp Q) (Lp.memLp d),body_mem s (Lp.memLp Q),
    rows s (Lp.memLp Q) (Lp.memLp d) (Lp.memLp v)
      (fun Y c h => (a Y c).trans (weak Y c h)),a⟩

/-- In the gap both the pressure and the mass coefficients vanish. -/
theorem physical_gap (s : WallPath.Side D B) {Q : ShellL2 D}
    (weak : ∀ Y, ContDiff ℝ 1 Y → tsupport Y ⊆ interior D →
      magnetic D B Q μ Y = 0) :
    Physical D B Q 0 0 μ 0 0 (magnetic D B Q μ) := by
  have z : MemLp (0 : Space → Space) 2 (volume.restrict D) := MemLp.zero
  have p : MemLp (0 : Space → ℝ) 2 (volume.restrict D) := MemLp.zero
  have a (Y) (c : ContDiff ℝ 1 Y) :
      flux D (row B Q 0 μ 0) (source B Q 0 μ 0) Y = magnetic D B Q μ Y := by
    rw [(green_formula s c (Lp.memLp Q) p z).2,zero_mul,zero_mul,add_zero,sub_zero]
    rfl
  exact ⟨pressure_mem s (Lp.memLp Q) p,body_mem s (Lp.memLp Q),
    rows s (Lp.memLp Q) p z (fun Y c h => (a Y c).trans (weak Y c h)),a⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
