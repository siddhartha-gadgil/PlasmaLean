/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRegular

/-! # An integrable envelope for the generator error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

def Approx (D : Set Space) (y : SI.System W) (i : Fin 4)
    (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ G : Gross.Tree.Kinetic.State → ℝ, Integrable G (occupied D y i 0 10) ∧
    ∀ ε > (0:ℝ), ∃ v ∈ tests y i, ∀ s ∈ chamber D y i 0 10,
      |v.1 s - u.1 s| ≤ ε*C ∧ |v.2.1 s - u.2.1 s| ≤ ε*G s

theorem scaled_err {x y x' y' a b : ℝ} (t : |x'-x| ≤ ε) (m : |y'-y| ≤ ε * SI.light) :
    |x'*a+b*y'-(x*a+b*y)| ≤ ε*(|a|+|b| * SI.light) := by
  rw [show x'*a+b*y'-(x*a+b*y) = (x'-x)*a+b*(y'-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right t (abs_nonneg _))
    (mul_le_mul_of_nonneg_left m (abs_nonneg _))).trans_eq (by ring)

theorem scaled_approx (d : Cuts.Regular D) (h : u ∈ tests y i) (a : ContDiff ℝ 1 φ) :
    Approx D y i (Jet.product (frequency y i) (scalar i φ) u) := by
  have := occupied_finite d y i 0 10
  obtain ⟨c,_,k⟩ := Maximal.regularity d h
  have cp := Kinetic.compact d y i 0 10
  obtain ⟨C,q⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  have f := compact_int cp (occupied_inside d y i 0 10) c
  refine ⟨|C|,abs_nonneg _,fun s => |u.2.1 s| + |u.1 s| * SI.light,
    k.abs.add (f.abs.mul_const SI.light),?_⟩
  intro ε e
  let F := fun z : Kinetic.State => z.2.1
  obtain ⟨g,v,w⟩ := approximate a (cp.image (show Continuous F from continuous_snd.fst)) e
  refine ⟨_,(Kinetic.closed y i).mul _ (Orbit.Magnetic.scalar_mem y i v) _ h,?_⟩
  intro s hs
  obtain ⟨b,m⟩ := w _ (mem_image_of_mem F hs)
  constructor
  · change |g s.2.1 * u.1 s - φ s.2.1 * u.1 s| ≤ _
    rw [← sub_mul,abs_mul]
    exact mul_le_mul b ((Real.norm_eq_abs _).symm.trans_le ((q _ hs).trans (le_abs_self C)))
      (abs_nonneg _) e.le
  rw [product_drift,product_drift]
  apply scaled_err b
  change |(fderiv ℝ g (F s) - fderiv ℝ φ (F s)) (SI.speed i s.2.2)| ≤ _
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul m (SI.speed_le _ _) (norm_nonneg _) e.le)

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
