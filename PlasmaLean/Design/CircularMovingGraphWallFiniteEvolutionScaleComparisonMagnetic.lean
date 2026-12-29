/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonIdeal

/-! # Mean square control of the two physical magnetic fields -/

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

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable {U B₀ E₀ Z : ℝ}

def magneticError (r : MeteredRun w.v w.H x y perm p P₀ R N Q l s
    (fun i z => α i/z^3) w.W M Λ tol) (P : ℝ → Space ≃ₜ Space) (t : ℝ) (z : Space) :=
  r.system.B t z - magneticUnit perm • (ideal w (SI.light*Λ) P t z).1

theorem field_comparison (a : 0 < SI.light*Λ)
    (h : r.FieldBound E₀ B₀) (ht : t ∈ Icc (0:ℝ) 10)
    (u : MeteredRun.SquareBound (Dilation.back (SI.light*Λ) ⁻¹' w.W)
      (SI.light*Λ) U (change w (SI.light*Λ) P t)) :
    MeteredRun.SquareBound (Dilation.back (SI.light*Λ) ⁻¹' w.W)
      (SI.light*Λ) (2*(B₀ + ‖magneticUnit perm‖^2*U))
      (magneticError r (path a P) t) := by
  apply difference a (h _ ht).2 u (A:=fun v => magneticUnit perm • v.1) (by fun_prop)
  · intro v
    rw [norm_smul,Prod.norm_def]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  have m := w.wall.wall.op.measurableSet.preimage
    (show Measurable (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae r.initial] with z hz j
  rw [magneticError,Pi.sub_apply,(j hz).2,change_eq w a,Prod.fst_sub,equilibrium,smul_sub]
  simp only
  abel

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
