/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellPeriods

/-! # A regularity criterion from conserved periods in Hilbert space -/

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



variable {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞ω}

/-- If all transported states pair equally with the weighted state,
their differences lie in a fixed orthogonal summand. A local resolvent
therefore recovers the states with the regularity of the weight. -/
theorem period_criterion {M : U → E →L[ℝ] E} {X : U → E} {d : ℝ}
    (c : ContDiffAt ℝ n M 0) (z : M 0 = ContinuousLinearMap.id ℝ E)
    (p : ∀ᶠ t in 𝓝 (0:U), ∀ r, ⟪M t (X t),X r⟫ = d) :
    ContDiffAt ℝ n X 0 := by
  let A : Submodule ℝ E :=
    { carrier := {y | ∀ r, ⟪y,X r - X 0⟫ = 0}
      add_mem' := by
        intro x y a b r
        rw [inner_add_left,a r,b r,add_zero]
      zero_mem' := fun _ => inner_zero_left _
      smul_mem' := by
        intro k x hx r
        rw [real_inner_smul_left,hx r,mul_zero] }
  let N := Aᗮ
  have diff (t) : X t - X 0 ∈ N := fun y hy => hy t
  have mem : ∀ᶠ t in 𝓝 (0:U), M t (X t) ∈ Nᗮ := by
    filter_upwards [p] with t ht
    refine A.le_orthogonal_orthogonal (show M t (X t) ∈ A from ?_)
    intro r
    rw [inner_sub_right,ht,ht,sub_self]
  have b : X 0 ∈ Nᗮ := by simpa only [z,ContinuousLinearMap.id_apply] using mem.self_of_nhds
  have t : Tendsto M (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ E)) := z ▸ c.continuousAt.tendsto
  have r := (t.eventually (Weighted.near N)).mono fun _ h => h.1
  let H := fun u => Weighted.system N (M u)
  have s : ContDiffAt ℝ n H 0 :=
    contDiffAt_const.add (contDiffAt_const.clm_comp (c.sub contDiffAt_const))
  have q : ContDiffAt ℝ n (fun u => (H u).inverse (X 0)) 0 :=
    (r.self_of_nhds.contDiffAt_map_inverse.comp (f:=H) 0 s).clm_apply contDiffAt_const
  refine q.congr_of_eventuallyEq ?_
  filter_upwards [r,mem] with u hu au
  have a : H u (X u) = X 0 := by
    change X u + N.starProjection (M u (X u) - X u) = _
    have e := N.starProjection_eq_self_iff.mpr (diff u)
    rw [map_sub,N.starProjection_apply_eq_zero_iff.mpr b,sub_zero] at e
    rw [map_sub,N.starProjection_apply_eq_zero_iff.mpr au,e]
    abel
  rw [← a]
  exact (hu.inverse_apply_self _).symm

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
