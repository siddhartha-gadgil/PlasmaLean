/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingCompatible
public import PlasmaLean.Design.CircularScaledSurface
public import PlasmaLean.Design.CircularScaledMetric

/-! # One pressure model for the whole complex neighbourhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

structure Model {g : MetricData} {κ : ℝ} (a : Surface g κ) (γ : ℝ)
    {q : Plan} (u : Setup q) : Prop where
  slope : u.a = κ
  rate : q.γ = γ
  initial : ∀ t, u.seed t = a.l
  ham : u.H = a.f.H
  speed : u.V = a.f.V
  good : ∀ t z v, u.tube t z v → a.f.Good t z (Setup.position v)
  width : q.s ≤ a.s
  pos : 0 < q.e
  fixed : ∀ x ∈ patch κ (2*γ) 1, Allowed q x ∧ u.Tube x

variable {g : MetricData} {κ γ : ℝ} {a : Surface g κ} {q : Plan} {u : Setup q}

open ComplexMetric

theorem setup (a : Surface g κ) (pg : 0 < γ) (lg : γ ≤ 1)
    (hκ : κ ∈ retained (2*γ) 1) {R : ℝ} (pr : 0 < R) :
    ∃ q : Plan, ∃ u : Setup q, q.r/2 ≤ R ∧ Model a γ u := by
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
  have good (z) (hz : z ∈ strip r) : a.f.Control κ n 0 z (a.l.state z) :=
    interior_subset (ctl 0 (by simpa using hr.le) z hz (a.l.state z) (by simpa using hr.le))
  have bal := balance (start.smooth 0 (mem_ball_self hr)) good (fun z =>
    real_balance a.ext a.reg (z := z) (a.x _) (a.j _) (a.u _) (a.w z) (a.y z)
      (a.en z) (a.az z) (a.vel z))
  let u : Seed d := ⟨κ,a.f.H,a.f.V,fun _ => a.l,start,fun _ _ z _ => a.j z,
    bal,hκ,fun _ _ => a.zero,fun _ _ => by funext z; simp [slice,a.id]⟩
  have tube : u.setup.Tube u.a := by
    apply ComplexMetric.tube (n := n) a.ext a.per rfl rfl le_rfl le_rfl le_rfl le_rfl
    intro t ht z hz v hv
    have pt : ‖t‖ < r := by simpa [mem_ball,d] using ht
    exact ctl t pt.le z hz v (hv.trans (show 2*b ≤ r by linarith))
  refine ⟨_,u.wider,(half_le_self pb.le).trans bR,rfl,rfl,fun _ => rfl,rfl,rfl,?_,
    le,(d.enlarge.choose u.a).pos,?_⟩
  · intro t z v h
    have pt : ‖t‖ < r := by simpa using! mem_ball.mp h.1
    have y : a.f.Control κ n t z v := interior_subset
      (ctl t pt.le z h.2.1 v (h.2.2.trans (show b/2 ≤ r by linarith)))
    exact y.good
  · intro x hx
    refine ⟨(d.enlarge.choose u.a).ok x hx,u.move tube ?_⟩
    have k : x ∈ Icc (κ-1) (κ+1) := hx.2
    change |x-κ| ≤ 1
    exact abs_le.mpr (by constructor <;> linarith [k.1,k.2])

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
