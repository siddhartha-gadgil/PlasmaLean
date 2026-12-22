/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpGeometry
public import PlasmaLean.Design.CircularJumpOrbitControl
public import PlasmaLean.Design.CircularSlitBalance
public import PlasmaLean.Design.CircularSlitTube

/-! # Constructing the balanced seed and all complex bounds from surface data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric ComplexMetric
namespace AffineSurface
variable {g : MetricData} {ω β : ℝ} (a : AffineSurface g ω β)

theorem prepare_constant {γ R : ℝ} (pg : 0 < γ) (lg : γ ≤ 1)
    (pr : 0 < R) : ∃ q : Plan, ∃ u : Setup q, q.γ = γ ∧ u.a = ω ∧ q.r/2 ≤ R ∧
      (∀ t, u.seed t = u.seed 0) ∧ g.FitsSetup u a.p ∧ (∀ t, (u.seed t).b = β) ∧ 0 < q.e ∧
      ∀ x ∈ patch ω (2*γ) 1, Allowed q x ∧ u.Tube x := by
  obtain ⟨n,r,hr,le,ctl⟩ := a.controls
  let b := min (min R (r/2)) (1/2)
  have pb : 0 < b := by unfold b; positivity
  have bc : b ≤ 1/2 := min_le_right _ _
  have br : b ≤ r/2 := (min_le_left _ _).trans (min_le_right _ _)
  have bR : b ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have pc : 0 < cap n := by unfold cap; positivity
  let d : Settings := ⟨r,r,cap n,cap n,(cap n)⁻¹,cap n,γ,b,hr,hr,pc.le,pc.le,
    inv_pos.mpr pc,pc.le,pg,lg,pb,bc⟩
  have start := a.smooth.constant_disc a.re le r
  have good (z) (hz : z ∈ strip r) : a.f.Control ω n 0 z (a.l.state z) :=
    interior_subset (ctl 0 (by simpa using hr.le) z hz (a.l.state z) (by simpa using hr.le))
  have bal := balance (start.smooth 0 (mem_ball_self hr)) good (fun z =>
    real_balance a.ext a.reg (z := z) (a.x _) (a.j _) (a.u _) (a.w z) (a.y z)
      (a.en z) (a.az z) (a.vel z))
  let q := d.plan (d.choose ω).run
  let u : Setup q := ⟨ω,a.f.H,a.f.V,fun _ => a.l,start,fun _ _ z _ => a.j z,bal⟩
  let q' := d.enlarge.plan (d.enlarge.choose ω).run
  let u' : Setup q' := ⟨ω,a.f.H,a.f.V,fun _ => a.l,start,fun _ _ z _ => a.j z,bal⟩
  refine ⟨q',u',rfl,rfl,(half_le_self pb.le).trans bR,fun _ => rfl,
    ⟨⟨a.f,a.ext,rfl,rfl⟩,fun _ _ => by funext z; simp [u',slice,a.id],fun _ _ => a.w⟩,
    fun _ => a.period,(d.enlarge.choose ω).pos,?_⟩
  intro x hx
  refine ⟨(d.enlarge.choose ω).ok x hx,?_⟩
  have move (h : u.Tube u.a) : u'.Tube x := by
    have field {F} (f : u.AnalyticField F) : u'.AnalyticField F :=
      ⟨f.hol,f.xa,f.xu,f.real⟩
    refine ⟨field h.H,field h.V,field h.Q,h.ind,h.diff,h.bounds,h.lower,?_⟩
    intro t z v hv
    obtain ⟨e,r⟩ := h.localBound t z v hv
    refine ⟨⟨e.hol,fun y hy => (e.bound y hy).trans
      (le_add_of_nonneg_right (add_nonneg d.hL d.hr.le))⟩,?_⟩
    have mem : x ∈ Icc (ω-1) (ω+1) := hx.2
    exact winding_move r (h.bounds t z v hv).1
      (show |x-ω| ≤ 1 by rw [abs_le]; constructor <;> linarith [mem.1,mem.2])
  apply move
  apply setup_tube (n := n) a.ext a.per rfl rfl le_rfl le_rfl le_rfl le_rfl
  intro t ht z hz v hv
  have pt : ‖t‖ < r := by simpa [mem_ball,q,Settings.plan,d] using ht
  exact ctl t pt.le z hz v (hv.trans (show 2*b ≤ r by linarith))

theorem prepare {γ R : ℝ} (pg : 0 < γ) (lg : γ ≤ 1)
    (pr : 0 < R) : ∃ q : Plan, ∃ u : Setup q, q.γ = γ ∧ u.a = ω ∧ q.r/2 ≤ R ∧
      g.FitsSetup u a.p ∧ (∀ t, (u.seed t).b = β) ∧ 0 < q.e ∧
      ∀ x ∈ patch ω (2*γ) 1, Allowed q x ∧ u.Tube x := by
  obtain ⟨q,u,e,f,l,_,r⟩ := a.prepare_constant pg lg pr
  exact ⟨q,u,e,f,l,r⟩

end AffineSurface

end PlasmaLean.Circular.CoilControl.Newton
