/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDContract

/-! # Spacetime and spatial derivatives of the decoded state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

def read (i : Fin 3 → Index) (z : State) : Space :=
  WithLp.toLp 2 fun j => z (i j)

theorem read_smooth (i : Fin 3 → Index) : ContDiff ℝ ∞ (read i) :=
  (contDiff_piLp 2).mpr fun j => entry_smooth (i j)

def jet (u : ℝ → Profile Index) (t : ℝ) (x : Space) :=
  fderiv ℝ (Function.uncurry u) (t,x)

def N (u : ℝ → Profile Index) (t : ℝ) (x : Space) := number (u t x)
def U (u : ℝ → Profile Index) (t : ℝ) (x : Space) := flow (u t x)
def G (u : ℝ → Profile Index) (t : ℝ) (x : Space) := flux (u t x)

variable (c : ContDiffAt ℝ 2 (Function.uncurry u) (t,x))
include c

theorem smooth_N : ContDiffAt ℝ 2 (Function.uncurry (N u)) (t,x) :=
  (number_smooth.of_le (by simp)).contDiffAt.comp _ c
theorem smooth_U : ContDiffAt ℝ 2 (Function.uncurry (U u)) (t,x) :=
  (flow_smooth.of_le (by simp)).contDiffAt.comp _ c
theorem smooth_G : ContDiffAt ℝ 2 (Function.uncurry (G u)) (t,x) :=
  (flux_smooth.of_le (by simp)).contDiffAt.comp _ c

theorem dt_N (w : ℝ × Space) :
    fderiv ℝ (Function.uncurry (N u)) (t,x) w = jet u t x w den := by
  let q := Function.uncurry u
  have h : DifferentiableAt ℝ q (t,x) := c.differentiableAt (by norm_num)
  change fderiv ℝ (fun y => 1 + q y den) (t,x) w = _
  rw [fderiv_const_add,fderiv_apply h]
  rfl

theorem dt_read (i : Fin 3 → Index) (w : ℝ × Space) (j : Fin 3) :
    fderiv ℝ (read i ∘ Function.uncurry u) (t,x) w j = jet u t x w (i j) := by
  let q := Function.uncurry u
  have h : DifferentiableAt ℝ q (t,x) := c.differentiableAt (by norm_num)
  have k := ((read_smooth i).differentiable (by simp) _).comp (t,x) h
  have e := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp _ k.hasFDerivAt
  have d : fderiv ℝ (fun y => q y (i j)) (t,x) w = jet u t x w (i j) := by
    rw [fderiv_apply h]
    rfl
  exact (congrArg (fun l : ℝ × Space →L[ℝ] ℝ => l w) e.fderiv).symm.trans d

theorem space_read (i : Fin 3 → Index) (w : Space) (j : Fin 3) :
    fderiv ℝ (read i ∘ u t) x w j = jet u t x (0,w) (i j) := by
  have h := ((read_smooth i).differentiable (by simp) _).comp (t,x)
    (c.differentiableAt (by norm_num))
  have b := h.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  exact (congrArg (fun l : Space →L[ℝ] Space => l w j) b.fderiv).trans
    (dt_read c i (0,w) j)

theorem space_N (i : Fin 3) :
    fderiv ℝ (N u t) x (coordVec i) = column (jet u t x) i den := by
  exact (Cone.slice_derivative ((smooth_N c).differentiableAt (by norm_num)) i).trans
    (dt_N c _)

theorem trace_eq : trace (jet u t x) = fieldDiv (U u t) x := by
  exact Finset.sum_congr rfl fun i _ => (space_read c vel (coordVec i) i).symm

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
