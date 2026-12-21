/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitNeighbourhood
public import PlasmaLean.Design.CircularSlitBalance
public import PlasmaLean.Design.CircularSlitTube

/-! # Constructing the balanced seed and all complex bounds from surface data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric ComplexMetric
namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

theorem prepare {γ R : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1)
    (pr : 0 < R) : ∃ d : Settings, ∃ u : Seed d, d.γ = γ ∧ u.a = ω ∧ d.r/2 ≤ R ∧
      g.Matches u a.p ∧ u.setup.Tube u.a := by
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
  let u : Seed d := ⟨ω,a.f.H,a.f.V,fun _ => a.l,start,fun _ _ z _ => a.j z,
    bal,ha,fun _ _ => a.zero,fun _ _ => by funext z; simp [slice,a.id]⟩
  refine ⟨d,u,rfl,rfl,(half_le_self pb.le).trans bR,
    ⟨⟨a.f,a.ext,rfl,rfl⟩,fun _ _ => a.w⟩,?_⟩
  apply tube (n := n) a.ext a.per rfl rfl le_rfl le_rfl le_rfl le_rfl
  intro t ht z hz v hv
  have pt : ‖t‖ < r := by simpa [mem_ball,d] using ht
  exact ctl t pt.le z hz v (hv.trans (show 2*b ≤ r by linarith))

end Surface

end PlasmaLean.Circular.CoilControl.Newton
