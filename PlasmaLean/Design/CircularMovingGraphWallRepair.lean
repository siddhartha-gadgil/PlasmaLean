/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallError

/-! # Absorbing all four trace errors at fixed gaps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace CurvedFace

/-- The four flux densities and two heights on the reference charts.
The factor two accounts for the distortion of the volume test cost. -/
structure PulledLoads (i o : CurvedFace) (D : Set Space) (X Y U V : Plane → Space)
    (f g : Plane → ℝ) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  first : ∀ A, ClosedTest (closure (core i.R i.z)) A →
    (i.loadWork f X A)^2 ≤ 2*E * ∫ x in core i.R i.z, ‖A x‖^2
  middle : ∀ A, ClosedTest (closure (middleDomain i o)) A →
    (i.loadWork f Y A - o.loadWork g U A)^2 ≤
      2*E * ∫ x in middleDomain i o, ‖A x‖^2
  last : ∀ A, ClosedTest (closure D) A →
    (o.loadWork g V A)^2 ≤ 2*E * ∫ x in D, ‖A x‖^2

structure SmallTraces (i o : CurvedFace) (l : ℝ) (X Y U V : Plane → Space) (δ : ℝ) : Prop where
  a : i.SmallTangential (i.traceVector l i.X - X) δ
  b : i.SmallTangential (i.traceVector l i.Y - Y) δ
  c : o.SmallTangential (o.traceVector l o.X - U) δ
  d : o.SmallTangential (o.traceVector l o.Y - V) δ

private theorem one_load {a b E η H T : ℝ}
    (q : 0 < η) (r : 0 ≤ T) {h : ℝ}
    (l : b^2 ≤ 2*E*T) (e : (a-b)^2 ≤ η*h*T) (w : h ≤ H) :
    a^2 ≤ (6*E+3*η*H)*T := by
  have u : (a-b)^2 ≤ η*H*T := e.trans (by gcongr)
  nlinarith only [l,u,sq_nonneg (a-2*b),sq_nonneg b,sq_nonneg (a-b)]

private theorem two_loads {a b c d E η H K T : ℝ}
    (l : (c-d)^2 ≤ 2*E*T) (x : (a-c)^2 ≤ η*H*T) (y : (b-d)^2 ≤ η*K*T) :
    (a-b)^2 ≤ (6*E+3*η*(H+K))*T := by
  nlinarith only [l,x,y,sq_nonneg (c-d-(a-c)),sq_nonneg (c-d+(b-d)),sq_nonneg (a-c+(b-d))]

/-- Transfer the three closed-test bounds by paying an arbitrarily small
multiple of the two half-order energies. -/
theorem repair (i o : CurvedFace) (l : ℝ) {D : Set Space}
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (vac : o.LoadStokes D) (sv : range o.toTestFace.map ⊆ closure D)
    {η : ℝ} (pe : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X Y U V : Plane → Space} {f g : Plane → ℝ} {E : ℝ},
    SmallTraces i o l X Y U V δ → ContDiff ℝ 1 f → Periodic f →
    ContDiff ℝ 1 g → Periodic g → PulledLoads i o D X Y U V f g E →
    LoadBounds i o f g l (6*E+3*η*(i.loadHalf f+o.loadHalf g)) D := by
  have sub (k : CurvedFace) (ok : k.Outward (core k.R k.z)) :
      range k.toTestFace.map ⊆ closure (core k.R k.z) := by
    rw [k.closure_core_eq ok]
    exact subset_union_right
  have near : range i.toTestFace.map ⊆ closure (middleDomain i o) := fun _ hx =>
    subset_closure ⟨nest (sub i oi hx),disjoint_left.mp i.core_off.symm hx⟩
  have far : range o.toTestFace.map ⊆ closure (middleDomain i o) := fun _ hx =>
    closure_sdiff ⟨sub o oo hx,fun hn => disjoint_left.mp o.core_off (nest hn) hx⟩
  obtain ⟨left,right⟩ := i.loadStokes_shell o oi oo axis ci co nest
  obtain ⟨a,pa,A⟩ := (i.loadStokes_core oi axis ci).error (sub i oi) pe
  obtain ⟨b,pb,B⟩ := left.error near pe
  obtain ⟨c,pc,C⟩ := right.error far pe
  obtain ⟨d,pd,F⟩ := vac.error sv pe
  refine ⟨min (min a b) (min c d),by positivity,?_⟩
  intro X Y U V f g E small cf pf cg pg moved
  have u := i.loadHalf_nonneg f
  have v := o.loadHalf_nonneg g
  have en := moved.nonneg
  have cx : Continuous (i.traceVector l i.X) :=
    (jac_cont i.toClockFace).smul ((continuous_const (y := l)).smul i.ax.continuous)
  have cy : Continuous (i.traceVector l i.Y) :=
    (jac_cont i.toClockFace).smul ((continuous_const (y := l)).smul i.ay.continuous)
  have cu : Continuous (o.traceVector l o.X) :=
    (jac_cont o.toClockFace).smul ((continuous_const (y := l)).smul o.ax.continuous)
  have cv : Continuous (o.traceVector l o.Y) :=
    (jac_cont o.toClockFace).smul ((continuous_const (y := l)).smul o.ay.continuous)
  refine ⟨cf.continuous,cg.continuous,by positivity,?_,?_,?_⟩
  · intro T test
    rw [← work_X]
    exact one_load pe (integral_nonneg fun _ => sq_nonneg _) (moved.first T test)
      (A cx (small.a.mono ((min_le_left _ _).trans (min_le_left _ _))) cf pf test)
      (le_add_of_nonneg_right v)
  · intro T test
    rw [← work_Y,← work_X]
    exact two_loads (moved.middle T test)
      (B cy (small.b.mono ((min_le_left _ _).trans (min_le_right _ _))) cf pf test)
      (C cu (small.c.mono ((min_le_right _ _).trans (min_le_left _ _))) cg pg test)
  · intro T test
    rw [← work_Y]
    exact one_load pe (integral_nonneg fun _ => sq_nonneg _) (moved.last T test)
      (F cv (small.d.mono ((min_le_right _ _).trans (min_le_right _ _))) cg pg test)
      (le_add_of_nonneg_left u)

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
