/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditKernel

/-! # Smoothing with an inward shift of each source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric

def point (V : Space → Space) (t : ℝ) (y : Space) := y + t • V y

def mask (V : Space → Space) (t : ℝ) (x y : Space) := kernel t (x - point V t y)

def motion (V : Space → Space) (t : ℝ) (X : ShellL2 D) (x : Space) :=
  ∫ y in D, mask V t x y • X y

theorem smooth_point (r : ContDiff ℝ 1 V) (t : ℝ) :
    ContDiff ℝ 1 (point V t) := by unfold point; fun_prop

theorem smooth_mask (r : ContDiff ℝ 1 V) (t : ℝ) (x : Space) :
    ContDiff ℝ 1 (mask V t x) :=
  (smooth_kernel t).comp (contDiff_const.sub (smooth_point r t))

theorem derivative_mask (r : ContDiff ℝ 1 V) (t : ℝ) (x y z : Space) :
    fderiv ℝ (mask V t x) y z =
      - fderiv ℝ (kernel t) (x - point V t y) (z + t • fderiv ℝ V y z) := by
  have h := (hasFDerivAt_id (𝕜:=ℝ) y).add
    (((r.differentiable one_ne_zero y).hasFDerivAt).const_smul t)
  have e := ((smooth_kernel t).differentiable one_ne_zero _).hasFDerivAt.comp y
    (h.const_sub x)
  unfold mask
  erw [e.fderiv]
  exact map_neg (fderiv ℝ (kernel t) (x - point V t y)) (z + t • fderiv ℝ V y z)

theorem motion_support (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (c : Centered D V t) (X : ShellL2 D) :
    tsupport (motion V t X) ⊆ interior D := by
  let g (z : Space × Space) := point V t z.1 + z.2
  let K := (closure D) ×ˢ closedBall (0 : Space) t
  have cg : Continuous g :=
    ((smooth_point r t).continuous.comp continuous_fst).add continuous_snd
  have h : g '' K ⊆ interior D := by
    rintro _ ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
    apply c y hy
    change point V t y + z ∈ closedBall (point V t y) t
    rw [mem_closedBall,add_comm,dist_add_self_left]
    exact mem_closedBall_zero_iff.mp hz
  refine Subset.trans (closure_minimal ?_
    ((cp.prod (isCompact_closedBall (0 : Space) t)).image cg).isClosed) h
  intro x hx
  by_contra a
  apply hx
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have m : x - point V t y ∉ closedBall (0:Space) t := fun b =>
    a ⟨(y,x - point V t y),⟨subset_closure hy,b⟩,add_sub_cancel _ _⟩
  have e : mask V t x y = 0 :=
    show kernel t (x - point V t y) = 0 from
      image_eq_zero_of_notMem_tsupport (mt (@support _ p _) m)
  rw [e,zero_smul]

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
