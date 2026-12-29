/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinODE
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinIntegral

/-! # Interior test spaces and smooth finite-dimensional displacements -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Galerkin

open Quadratic

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}


/-- The regularity and support appearing in the open-shell equation. -/
def Test (D : Set Space) (X : Space → Space) :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ D

/-- Independent trial displacements, compactly supported away from both
sheets. No common distance to the sheets is presumed as their number grows. -/
structure Columns (D : Set Space) (Y : ι → Space → Space) : Prop where
  smooth : ∀ i, ContDiff ℝ 3 (Y i)
  compact : ∀ i, HasCompactSupport (Y i)
  support : ∀ i, tsupport (Y i) ⊆ D

def shift (Y : ι → Space → Space) (a : ι → ℝ) (x : Space) :=
  ∑ i, a i • Y i x

def pairing (D : Set Space) (W Y : Space → Space) := ∫ x in D, ⟪W x,Y x⟫

open scoped Classical in
structure Dual (D : Set Space) (W Y : ι → Space → Space) : Prop extends Columns D Y where
  tests : ∀ i, Test D (W i)
  pair : ∀ i j, pairing D (W i) (Y j) = (if i = j then 1 else 0)

theorem shift_zero (Y : ι → Space → Space) (x : Space) : shift Y 0 x = 0 := by
  simp [shift]

theorem shift_rate {a : ℝ → ι → ℝ} {v : ι → ℝ} (e : HasDerivAt a v t)
    (Y : ι → Space → Space) (x : Space) :
    HasDerivAt (fun s => shift Y (a s) x) (shift Y v x) t := by
  unfold shift
  exact HasDerivAt.fun_sum fun i _ =>
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t e).smul_const _

theorem shift_jet {a : ℝ → ι → ℝ} (c : ContDiff ℝ 3 a)
    (Y : ι → Space → Space) (x : Space) (t : ℝ) :
    deriv (fun s => shift Y (a s) x) t = shift Y (deriv a t) x ∧
    deriv (deriv (fun s => shift Y (a s) x)) t = shift Y (deriv (deriv a) t) x := by
  have e (s) := (shift_rate (c.differentiable (by norm_num) s).hasDerivAt Y x).deriv
  refine ⟨e t,?_⟩
  rw [funext e]
  have q : ContDiff ℝ 2 (deriv a) :=
    (c.fderiv_right (by norm_num)).clm_apply (contDiff_const (c:=(1:ℝ)))
  exact (shift_rate (q.differentiable (by norm_num) t).hasDerivAt Y x).deriv

namespace Columns

variable (h : Columns D Y)
include h

theorem regular : ContDiff ℝ 3 (Function.uncurry (shift Y)) := by
  have s (i : ι) : ContDiff ℝ 3 (fun z : (ι → ℝ) × Space => z.1 i) :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  exact ContDiff.sum fun i _ => (s i).smul ((h.smooth i).comp contDiff_snd)

theorem frame : ContDiff ℝ 2
    (fun z : (ι → ℝ) × Space => fderiv ℝ (shift Y z.1) z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have f : ContDiffAt ℝ 3 (Function.uncurry
      (fun p : (ι → ℝ) × Space => shift Y p.1)) (z,z.2) :=
    (h.regular.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffAt
  exact f.fderiv contDiffAt_snd (by norm_num)

theorem fixed :
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ a, tsupport (shift Y a) ⊆ K := by
  let K := ⋃ i, tsupport (Y i)
  have k : IsCompact K := isCompact_iUnion (fun i => (h.compact i).isCompact)
  refine ⟨K,k,iUnion_subset h.support,fun a => closure_minimal ?_ k.isClosed⟩
  intro x hx
  by_contra q
  exact hx (Finset.sum_eq_zero fun i _ => by
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (Y i) from
      fun h => q (mem_iUnion.mpr ⟨i,h⟩)),smul_zero])

end Columns

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
