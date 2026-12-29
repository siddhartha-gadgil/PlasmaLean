/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMagnetic

/-! # Mean square control of every component of the material stress -/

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

def stressError (r : MeteredRun w.v w.H x y perm p P₀ R N Q l s
    (fun i z => α i/z^3) w.W M Λ tol) (P : ℝ → Space ≃ₜ Space) (t : ℝ)
    (X Y z : Space) :=
  r.stressSI t X Y z - (ideal w (SI.light*Λ) P t z).2 * ⟪X,Y⟫

theorem stress_comparison (a : 0 < SI.light*Λ)
    (h : r.PressureBound Z) (ht : t ∈ Icc (0:ℝ) 10)
    (u : MeteredRun.SquareBound (Dilation.back (SI.light*Λ) ⁻¹' w.W)
      (SI.light*Λ) U (change w (SI.light*Λ) P t))
    {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    MeteredRun.SquareBound (Dilation.back (SI.light*Λ) ⁻¹' w.W)
      (SI.light*Λ) (2*(Z+U)) (stressError r (path a P) t X Y) := by
  have b (v : Values) : ‖v.2 * ⟪X,Y⟫‖ ≤ 1 * ‖v‖ := by
    rw [norm_mul,one_mul,Prod.norm_def]
    apply le_trans _ (le_max_right _ _)
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (norm_inner_le_norm X Y).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  rw [show 2*(Z+U) = 2*(Z+1^2*U) by ring]
  apply difference a (shrink (h t ht X Y hx hy) a _) u
    (A:=fun v => v.2 * ⟪X,Y⟫) (by fun_prop) b
  filter_upwards [ae_restrict_of_ae r.stress_initial] with z j
  rw [stressError,Pi.sub_apply,j X Y,change_eq w a,Prod.snd_sub,equilibrium,
    MeteredRun.equilibriumStress]
  simp only
  ring

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
