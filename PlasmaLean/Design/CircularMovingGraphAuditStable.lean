/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSmooth

/-! # Preserving the exact wall constants for C¹ traces -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallL2

open scoped Classical

variable {i o : CurvedFace} {l μ p q : ℝ} {U V D K W : Set Space}
    {M : CurvedFace → ℝ → ℝ} {δ J E : ℝ} {X Y T Z : Map3} {f g : Label}

private theorem estimate {x y a b t ε : ℝ} (pe : 0 < ε)
    (s : x^2 ≤ 2*E*t) (d : (x-y)^2 ≤ 2*ε^2*(a+b)*t) :
    y^2 ≤ 2*((1+ε)*(E+ε*(a+b)))*t := by
  apply le_of_mul_le_mul_left _ pe
  nlinarith only [sq_nonneg ((1+ε)*x-y),
    mul_le_mul_of_nonneg_left s (show 0 ≤ (1+ε)*ε by positivity),
    mul_le_mul_of_nonneg_left d (show 0 ≤ 1+ε by positivity)]

theorem approximate_loads (r : ReferenceStack i o l μ p q U V D)
    (u : WallBuffer o K W) (pδ : 0 < δ)
    (small : SmallTraces i o l X Y T Z (δ/2))
    (cf : ContDiff ℝ 1 f) (pf : Periodic f) (cg : ContDiff ℝ 1 g) (pg : Periodic g)
    (moved : PulledLoads i o (W \ core o.R o.z) X Y T Z f g E)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ X' Y' T' Z' : Map3, CurvedFace.SmallTraces i o l X' Y' T' Z' δ ∧
      PulledLoads i o (W \ core o.R o.z) X' Y' T' Z' f g
        ((1+ε)*(E+ε*(i.loadHalf f + o.loadHalf g))) := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨d,dp,go⟩ := r.oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos dp,half_lt_self dp⟩ 0).1⟩)
  have md := u.op.measurableSet.diff r.dom.oo.measurableSet
  have cd := u.cp.of_isClosed_subset isClosed_closure
    (closure_mono (show W \ core o.R o.z ⊆ W from sdiff_subset))
  have sd : W \ core o.R o.z ⊆ (core o.R o.z)ᶜ := fun _ h => h.2
  have sv : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ u.gap
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have outside : range o.toTestFace.map ⊆ closure (W \ core o.R o.z) :=
    fun _ h => subset_closure ⟨sv h,disjoint_left.mp o.core_off.symm h⟩
  have vac := o.loadStokes_vacuum r.oo (r.nest (subset_closure axis)) r.dom.co md cd sd
    u.op sv Subset.rfl
  have pe2 := pow_pos pe 2
  have sub (k : CurvedFace) (ok : k.Outward (core k.R k.z)) :
      range k.toTestFace.map ⊆ closure (core k.R k.z) := by
    rw [k.closure_core_eq ok]
    exact subset_union_right
  have near : range i.toTestFace.map ⊆ closure (middleDomain i o) := fun _ hx =>
    subset_closure ⟨r.nest (sub i r.oi hx),disjoint_left.mp i.core_off.symm hx⟩
  have far : range o.toTestFace.map ⊆ closure (middleDomain i o) := fun _ hx =>
    closure_sdiff ⟨sub o r.oo hx,fun hn => disjoint_left.mp o.core_off (r.nest hn) hx⟩
  obtain ⟨left,right⟩ := i.loadStokes_shell o r.oi r.oo axis r.dom.ci r.dom.co r.nest
  obtain ⟨a,pa',A⟩ := error (i.loadStokes_core r.oi axis r.dom.ci) (sub i r.oi) pe2
  obtain ⟨b,pb,B⟩ := error left near pe2
  obtain ⟨c,pc,C⟩ := error right far pe2
  obtain ⟨d,pd,F⟩ := error vac outside pe2
  obtain ⟨X',x,dx⟩ := small.a.smooth pδ pa'
  obtain ⟨Y',y,dy⟩ := small.b.smooth pδ pb
  obtain ⟨T',t,dt⟩ := small.c.smooth pδ pc
  obtain ⟨Z',z,dz⟩ := small.d.smooth pδ pd
  have u₁ := i.loadHalf_nonneg f
  have u₂ := o.loadHalf_nonneg g
  have en := moved.nonneg
  have cx : Continuous X := by
    have h : Continuous (i.traceVector l i.X) :=
      (jac_cont i.toClockFace).smul ((continuous_const (y := l)).smul i.ax.continuous)
    simpa using h.sub small.a.cont
  have cy : Continuous Y := by
    have h : Continuous (i.traceVector l i.Y) :=
      (jac_cont i.toClockFace).smul ((continuous_const (y := l)).smul i.ay.continuous)
    simpa using h.sub small.b.cont
  have ct : Continuous T := by
    have h : Continuous (o.traceVector l o.X) :=
      (jac_cont o.toClockFace).smul ((continuous_const (y := l)).smul o.ax.continuous)
    simpa using h.sub small.c.cont
  have cz : Continuous Z := by
    have h : Continuous (o.traceVector l o.Y) :=
      (jac_cont o.toClockFace).smul ((continuous_const (y := l)).smul o.ay.continuous)
    simpa using h.sub small.d.cont
  refine ⟨X',Y',T',Z',⟨x,y,t,z⟩,by positivity,?_,?_,?_⟩
  · intro P test
    apply estimate pe (moved.first P test)
    exact (A cx dx cf pf test).trans
      (mul_le_mul_of_nonneg_right (by
        nlinarith only [mul_nonneg (sq_nonneg ε) u₁,mul_nonneg (sq_nonneg ε) u₂]) (integral_nonneg fun _ => sq_nonneg _))
  · intro P test
    apply estimate pe (moved.middle P test)
    nlinarith only [B cy dy cf pf test,C ct dt cg pg test,
      sq_nonneg (i.loadWork f Y P - i.loadWork f Y' P + (o.loadWork g T P - o.loadWork g T' P))]
  · intro P test
    apply estimate pe (moved.last P test)
    exact (F cz dz cg pg test).trans
      (mul_le_mul_of_nonneg_right (by
        nlinarith only [mul_nonneg (sq_nonneg ε) u₁,mul_nonneg (sq_nonneg ε) u₂]) (integral_nonneg fun _ => sq_nonneg _))

theorem stable (s : StableLoads M i o l W δ J) (r : ReferenceStack i o l μ p q U V D)
    (u : WallBuffer o K W) (pδ : 0 < δ)
    (small : SmallTraces i o l X Y T Z (δ/2))
    (cf : ContDiff ℝ 1 f) (pf : Periodic f) (cg : ContDiff ℝ 1 g) (pg : Periodic g)
    (moved : PulledLoads i o (W \ core o.R o.z) X Y T Z f g E) :
    (1+M i l)*weightedRow i f f + (1+M o l)*weightedRow o g g ≤ E/2 ∧
      i.loadHalf f + o.loadHalf g ≤ J*E := by
  let cost (ε : ℝ) := (1+ε)*(E+ε*(i.loadHalf f + o.loadHalf g))
  have lim : Tendsto cost (𝓝[>] 0) (𝓝 E) := by
    have cont : Continuous cost := by unfold cost; fun_prop
    simpa [cost] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have bounds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1+M i l)*weightedRow i f f + (1+M o l)*weightedRow o g g ≤ cost ε/2 ∧
        i.loadHalf f + o.loadHalf g ≤ J*cost ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨_,_,_,_,st,v⟩ := approximate_loads r u pδ small cf pf cg pg moved hε
    exact s st cf pf cg pg v
  exact ⟨ge_of_tendsto (lim.div_const 2) (bounds.mono fun _ h => h.1),
    ge_of_tendsto (lim.const_mul J) (bounds.mono fun _ h => h.2)⟩

end WallL2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
