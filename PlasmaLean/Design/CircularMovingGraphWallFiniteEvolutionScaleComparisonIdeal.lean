/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonDifference

/-! # Physical magnetic field and pressure of the ideal run -/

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

open Classical in
/-- Magnetic field and material pressure at a laboratory point. The
plasma is advected on both sides of the inner interface. The exterior
vacuum is the original equilibrium on the fixed gap. -/
def ideal (w : Device τ b) (L : ℝ) (Q : ℝ → Space ≃ₜ Space) (t : ℝ) (y : Space) : Values :=
  if Dilation.back L y ∈ Plasma w then
    (pushField (Q t) (w.v.field w.H ∘ Dilation.back L) y,
      w.v.pressure 512696.52288 461426.870592 (Dilation.back L ((Q t).symm y)) *
      density (Q t) y ^ ((4:ℝ)/3))
  else equilibrium w (Dilation.back L y)

theorem change_eq (w : Device τ b) (p : 0 < L) (P : ℝ → Space ≃ₜ Space) (t : ℝ) (y : Space) :
    change w L P t y = ideal w L (path p P) t y - equilibrium w (Dilation.back L y) := by
  classical
  by_cases m : Dilation.back L y ∈ Plasma w
  · rw [ideal,ite_eq_left m,push_path,density_path,change,Function.comp_apply,variation,
      indicator_of_mem m,Pi.sub_apply,transported]
    change _ = (_,w.v.pressure _ _ (Dilation.back L ((conjugate p (P (L⁻¹*t))).symm y)) * _) - _
    rw [back_symm]
  rw [ideal,ite_eq_right m,sub_self,change,Function.comp_apply,variation,indicator_of_notMem m]

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
