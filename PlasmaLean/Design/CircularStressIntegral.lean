/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressRate
public import PlasmaLean.Design.CircularStressInvariant

/-! # Vanishing integral of the divergence of a field tangent to a bounding torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

theorem core_div {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (op : IsOpen (core R z)) (cp : IsCompact (closure (core R z)))
    {W : Space → Space} (hw : ContDiff ℝ 1 W) (hc : HasCompactSupport W)
    (tan : ∀ x, ∃ v, fderiv ℝ (torusMap R z) x v = W (torusMap R z x)) :
    ∫ x in core R z, fieldDiv W x = 0 := by
  obtain ⟨M,bound⟩ := hc.exists_bound_of_continuous hw.continuous
  obtain ⟨φ,start,ode,bij⟩ := GlobalODE.flow hw (K := 0) (C := M) (fun x => by simpa using bound x)
  have joint := JointFlow.joint hw start ode
  choose J j0 var diff using FlowVariation.launch hw joint start ode
  let a := fun t x => fieldDiv W (φ t x)
  have ca : Continuous (Function.uncurry a) := (QSRank.continuous_fieldDiv hw).comp joint
  have det (t : ℝ) (x : Space) : |(J x t).det| = factor a t x := by
    have d := determinant (A := fun u => fderiv ℝ W (φ u x)) (var x)
    have e := factor_unique ca x (g := fun u => (J x u).det) (by rw [j0]; exact LinearMap.det_id) d t
    rw [e,abs_of_pos (show 0 < factor a t x from Real.exp_pos _)]
  have fixed (t : ℝ) (ht : 0 ≤ t) :
      (∫ x in core R z, factor a t x) = ∫ _ in core R z, (1:ℝ) := by
    have ch := integral_image_eq_integral_abs_det_fderiv_smul volume op.measurableSet
      (fun x _ => (diff x t ht).hasFDerivWithinAt) (bij t).1.injOn (fun _ => (1:ℝ))
    rw [core_image emb hw tan start ode bij t] at ch
    simpa [det] using ch.symm
  simpa [a,start] using rate_zero ca op.measurableSet cp fixed

end Stress

end PlasmaLean.Circular.Construction.Flow
