/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Dual

/-! # Exact gradient tests of the three pulled loads -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y U V : Map3} {A B : Plane → Plane}
    {D : Set Space} {f g : Label} {E : ℝ}

private theorem closed_grad {u : Space → ℝ} (cu : ContDiff ℝ 2 u) :
    ClosedTest (closure D) (gradient u) :=
  ⟨univ,isOpen_univ,subset_univ _,(gradient_test cu).1.contDiffOn,
    fun x _ => (gradient_test cu).2 x⟩

theorem load_grad (coord : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = X q)
    {u : Space → ℝ} (cu : ContDiff ℝ 2 u) (f : Label) :
    i.loadWork f X (gradient u) = response A f (u ∘ i.toTestFace.map) := by
  unfold loadWork response
  apply integral_congr_ae
  filter_upwards with q
  have ck : ContDiff ℝ 1 i.toTestFace.map := i.ak.contDiff
  rw [inner_gradient_right,fderiv_comp q (cu.differentiable (by norm_num) _)
    (ck.differentiable one_ne_zero q),ContinuousLinearMap.comp_apply,coord,starRingEnd_apply,star_trivial]

theorem load_vanish (coord : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = X q)
    {u : Space → ℝ} (cu : ContDiff ℝ 2 u) (f : Label)
    (z : ∀ q, u (i.toTestFace.map q) = 0) :
    i.loadWork f X (gradient u) = 0 := by
  rw [load_grad coord cu,show u ∘ i.toTestFace.map = (fun _ => 0) from funext z]
  simp [response]

/-- Each interface is tested separately by making the potential zero
on the other. No assumption on traces of the volume fields is needed. -/
theorem regularity (r : Frame i X Y) (s : Frame o U V)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (h : Square f) (k : Square g) (load : PulledLoads i o D X Y U V f g E) :
    Half i f ∧ Half o g := by
  obtain ⟨a,b,ca,cb,ab,ea,eb⟩ := r.coordinates
  obtain ⟨c,d,cc,cd,cd',ec,ed⟩ := s.coordinates
  have pos : 0 ≤ 2*E := mul_nonneg (by norm_num) load.nonneg
  have pay {u : Space → ℝ} (du : ContDiff ℝ 2 u) (ku : HasCompactSupport u) (S : Set Space) :=
    mul_le_mul_of_nonneg_left (dirichlet_bound (du.of_le (by norm_num)) ku S) pos
  refine ⟨half h ca cb ab off.symm pos ?_ ?_,half k cc cd cd' off pos ?_ ?_⟩
  · intro u du ku _
    rw [← load_grad ea du]
    exact (load.first _ (closed_grad du)).trans (pay du ku _)
  · intro u du ku z
    have p := load.middle _ (closed_grad du)
    rw [load_vanish ec du g z,sub_zero,load_grad eb du] at p
    exact p.trans (pay du ku _)
  · intro u du ku z
    have p := load.middle _ (closed_grad du)
    rw [load_vanish eb du f z,zero_sub,neg_sq,load_grad ec du] at p
    exact p.trans (pay du ku _)
  · intro u du ku _
    rw [← load_grad ed du]
    exact (load.last _ (closed_grad du)).trans (pay du ku _)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
