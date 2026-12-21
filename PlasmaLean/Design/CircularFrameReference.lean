/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameImprove

/-! # Using the selected finite graph as the reference for the iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem reference_exists {τ s r : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)
    (h : CircleInput τ s r E) :
    ∃ N : ℝ, ∀ P : Angles → Angles,
      (∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x)) →
      Reference P g.H (fun t => r + g.V t) N := by
  let I := fun t => r + g.V t
  have per : Function.Periodic I (2*π) := fun t => congrArg (r + ·) (g.periodic t)
  have dp : Function.Periodic (deriv I) (2*π) := by
    intro t
    rw [← deriv_comp_add_const,show (fun u => I (u+2*π)) = I from funext per]
  have ci : ContDiff ℝ 17 I := contDiff_const.add g.bounds.1.2
  have cd := ci.continuous_deriv (by norm_num)
  obtain ⟨N,bN⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    cd.continuousOn
  refine ⟨max 0 N,fun P agree => ⟨le_max_left _ _,g.action h.2.2.1,fun t => (g.slope t).1,?_,
    twistStep τ s E,h.2.2.2.2.1,agree⟩⟩
  intro t
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  have le := bN _ (Ico_subset_Icc_self hn)
  rw [dp.sub_zsmul_eq n,Real.norm_eq_abs] at le
  exact le.trans (le_max_right _ _)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
