/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSurfaceGreen
public import PlasmaLean.Design.CircularMovingPotential

/-! # Green's second identity on three regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth

variable {b φ : Space → ℝ}

private def compactPotential (c : ContDiff ℝ 3 b) (k : HasCompactSupport b) : Potential univ where
  u := b
  Y := gradient b
  cu := c.of_le (by norm_num)
  cy := (gradient_test (c.of_le (by norm_num) : ContDiff ℝ 2 b)).1
  decay := by
    apply tendsto_const_nhds.congr'
    filter_upwards [k.isCompact.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm
  grad := fun _ _ _ => inner_gradient_left.symm

private theorem green_integral (U : Set Space) (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in U, b x * fieldDiv (gradient φ) x) - (∫ x in U, φ x * fieldDiv (gradient b) x) =
      ∫ x in U, fieldDiv (greenVector b φ) x := by
  have a : Integrable (fun x => b x * fieldDiv (gradient φ) x) :=
    (cb.continuous.mul (continuous_fieldDiv (compactPotential c k).cy)).integrable_of_hasCompactSupport
      (show HasCompactSupport (b * fieldDiv (gradient φ)) from kb.mul_right)
  have d : Integrable (fun x => φ x * fieldDiv (gradient b) x) :=
    (c.continuous.mul (continuous_fieldDiv (compactPotential cb kb).cy)).integrable_of_hasCompactSupport
      (show HasCompactSupport (φ * fieldDiv (gradient b)) from k.mul_right)
  rw [← integral_sub a.integrableOn d.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  exact ((compactPotential cb kb).pair_div (compactPotential c k) x trivial).symm

/-- Data supported away from a face make no contribution there. -/
theorem greenLoad_zero (i : CurvedFace) (off : Disjoint (tsupport b) (range i.toTestFace.map))
    (φ : Space → ℝ) : greenLoad i b φ = 0 := by
  unfold greenLoad
  have z (q : Plane) : i.toTestFace.map q ∉ tsupport b :=
    fun h => disjoint_left.mp off h (mem_range_self _)
  have g (q : Plane) : gradient b (i.toTestFace.map q) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => z q (grad_test_support (fun _ h => h) h))
  simp [SmoothBoundary.flux,greenVector,g,fun q => image_eq_zero_of_notMem_tsupport (z q)]

/-- Green's second identity for the core, with the chart orientation. -/
theorem green_core (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in core i.R i.z, b x * fieldDiv (gradient φ) x) -
      (∫ x in core i.R i.z, φ x * fieldDiv (gradient b) x) =
      -greenLoad i b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  exact core_gauss i oi axis ci d

/-- Green's second identity for the shell, with the chart orientation. -/
theorem green_shell (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (axis : circle 0 ∈ core i.R i.z) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in core o.R o.z \ core i.R i.z, b x * fieldDiv (gradient φ) x) -
      (∫ x in core o.R o.z \ core i.R i.z, φ x * fieldDiv (gradient b) x) =
      greenLoad i b φ - greenLoad o b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  exact shell_gauss i o oi oo ci co axis nest d

/-- Green's second identity for the exterior, with the chart orientation. -/
theorem green_exterior (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in (core i.R i.z)ᶜ, b x * fieldDiv (gradient φ) x) -
      (∫ x in (core i.R i.z)ᶜ, φ x * fieldDiv (gradient b) x) =
      greenLoad i b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  exact exterior_gauss i oi axis ci d (kb.smul_right.sub k.smul_right)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
