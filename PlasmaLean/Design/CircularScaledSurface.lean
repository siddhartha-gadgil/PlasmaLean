/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermGeometry
public import PlasmaLean.Design.CircularPowerAnalytic

/-! # Preservation of the lifted seed potential during preparation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Filter Topology Fields MeasureTheory Real
open PlasmaLean.Circular.Construction.Flow

theorem Labels.Smooth.analytic_W {l : Labels} {s : ℝ} (sm : l.Smooth s) (hs : 0 < s) :
    AnalyticOnNhd ℂ l.W (strip (s/2)) := by
  let f : Angular := fun z => l.W z - (l.b*z.1 + l.c*z.2)
  have hol (z) (hz : z ∈ strip s) : DifferentiableAt ℂ f z := by
    have d := (sm.w z hz).differentiableAt (by norm_num)
    exact d.sub ((differentiableAt_const l.b |>.mul differentiableAt_fst).add
      ((differentiableAt_const l.c).mul differentiableAt_snd))
  have pa (x y : ℂ) : f (x+2*π,y) = f (x,y) := by simp only [f,sm.wa]; ring
  have pu (x y : ℂ) : f (x,y+2*π) = f (x,y) := by simp only [f,sm.wu]; ring
  obtain ⟨A,p,b⟩ := bounded_periodic hs hol pa pu
  intro z hz
  have lag : AnalyticAt ℂ (fun w : Angles => l.b*w.1+l.c*w.2) z :=
    (analyticAt_const.mul analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)
  apply ((strip_analytic (half_pos hs) p b z hz).add lag).congr
  exact Eventually.of_forall fun w => by simp [f]

namespace RealSurface
variable {g : MetricData} {ω : ℝ} (a : RealSurface g ω)

include a in
theorem scaled_extend : ∃ d : Surface g ω, slice d.l.W = a.F ∧
    ∀ z : ℝ × ℝ, d.l.W (embedPoint z) = (a.F z : ℂ) := by
  have ex (F) (h : F ∈ ({g.a,g.b,g.c,g.e} : Set Label)) :=
    periodic_complexification F (a.hol F h) (a.pa F h) (a.pu F h)
  obtain ⟨A,ea,ax,au,ha⟩ := ex g.a (by simp)
  obtain ⟨B,eb,bx,bu,hb⟩ := ex g.b (by simp)
  obtain ⟨C,ec,cx,cu,hc⟩ := ex g.c (by simp)
  obtain ⟨E,ee,ex',eu,he⟩ := ex g.e (by simp)
  let f : ComplexMetric := ⟨A,B,C,E⟩
  obtain ⟨l,s,ps,sm,re,id,zero,eq⟩ := analytic_lift a.af a.fx a.fu periodic_complexification
  have sl : slice l.W = a.F := by
    funext z
    change (l.W (embedPoint z)).re = a.F z
    rw [eq,Complex.ofReal_re]
  refine ⟨⟨g.regular_of_periodic a.hol a.pa a.pu a.hc a.pd a.pe,f,
    fun z => ⟨ea z,eb z,ec z,ee z⟩,⟨?_⟩,?_,l,s,ps,sm,re,id,zero,
    fun z => fderiv ℝ a.F z (1,0),fun z => fderiv ℝ a.F z (0,1),?_,?_,
    a.en,fun z => (a.flow z).1,fun z => (a.flow z).2⟩,sl,eq⟩
  · intro F h x y
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨ax x y,au x y⟩
    · exact ⟨bx x y,bu x y⟩
    · exact ⟨cx x y,cu x y⟩
    · exact ⟨ex' x y,eu x y⟩
  · intro z F h
    simp only [f,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ha z
    · exact hb z
    · exact hc z
    · exact he z
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.2
  · intro z
    apply Complex.ext
    · simp [← sl,slice_deriv ps sm.w,Labels.state,readState,embedPoint]
    · exact (Labels.derivatives_real ps sm re z).2.2.2.1

end RealSurface

theorem ImmersedSeed.scaled_surface {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω) :
    ∃ a : Surface (induced K B) ω, slice a.l.W = h.F ∧ ∃ σ : ℝ, 0 < σ ∧
      AnalyticOnNhd ℂ a.l.W (strip σ) ∧ ∀ z : ℝ × ℝ, a.l.W (embedPoint z) = (h.F z : ℂ) := by
  obtain ⟨a,sl,eq⟩ := h.realSurface.scaled_extend
  exact ⟨a,sl,a.s/2,half_pos a.hs,a.smooth.analytic_W a.hs,eq⟩

open Metric ComplexMetric
namespace Surface
variable {g : MetricData} {ω : ℝ} (a : Surface g ω)

theorem scaled_prepare {γ R : ℝ} (pg : 0 < γ) (lg : γ ≤ 1) (ha : ω ∈ retained (2*γ) 1)
    (pr : 0 < R) : ∃ d : Settings, ∃ u : Seed d, d.γ = γ ∧ u.a = ω ∧ d.r/2 ≤ R ∧
      g.Matches u a.p ∧ u.setup.Tube u.a ∧ (∀ t, u.seed t = a.l) := by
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
    ⟨⟨a.f,a.ext,rfl,rfl⟩,fun _ _ => a.w⟩,?_,fun _ => rfl⟩
  apply tube (n := n) a.ext a.per rfl rfl le_rfl le_rfl le_rfl le_rfl
  intro t ht z hz v hv
  have pt : ‖t‖ < r := by simpa [mem_ball,d] using ht
  exact ctl t pt.le z hz v (hv.trans (show 2*b ≤ r by linarith))

end Surface

end PlasmaLean.Circular.CoilControl.Newton
