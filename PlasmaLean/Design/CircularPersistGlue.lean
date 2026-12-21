/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistLocal
public import PlasmaLean.Design.CircularPersistUnique
public import PlasmaLean.Design.CircularPersistPeriodic

/-! # Gluing the local lifts by angular uniqueness -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} (d : SectionWitness F R z ι)

def branch (P : Plane → Plane) (x y : Plane) :=
  y ∈ strip d ∧ d.chart.C y = P (d.chart.C x) ∧ dist y (d.chart.R x) < 1

open Classical in
def lifted (P : Plane → Plane) (x : Plane) :=
  if h : ∃ y, branch d P x y then h.choose else d.chart.R x

variable {P : Plane → Plane} {x y : Plane}

theorem lifted_eq (h : branch d P x y) : lifted d P x = y := by
  have ex : ∃ z, branch d P x z := ⟨y,h⟩
  rw [lifted,dite_eq_left ex]
  have k := ex.choose_spec
  apply chart_unique d k.1 h.1 (k.2.1.trans h.2.1.symm)
  exact (dist_triangle _ (d.chart.R x) _).trans_lt (by
    rw [dist_comm _ y]
    linarith [k.2.2,h.2.2])

theorem lifted_period (h : branch d P x y) :
    lifted d P (x + ((2*π,0) : Plane)) = lifted d P x + ((2*π,0) : Plane) := by
  rw [lifted_eq d h]
  apply lifted_eq
  refine ⟨?_,?_,?_⟩
  · simpa [strip] using h.1
  · rw [(chart_periodic d y).1,(chart_periodic d x).1,h.2.1]
  · rw [(chart_periodic d x).2,dist_add_right]
    exact h.2.2

theorem lifted_degree (P : Plane → Plane) (x : Plane) :
    lifted d P (x + ((2*π,0) : Plane)) = lifted d P x + ((2*π,0) : Plane) := by
  classical
  by_cases h : ∃ y, branch d P x y
  · exact lifted_period d h.choose_spec
  let t : Plane := (2*π,0)
  have no : ¬ ∃ y, branch d P (x+t) y := by
    rintro ⟨y,hy⟩
    apply h
    refine ⟨y-t,?_,?_,?_⟩
    · simpa [strip,t] using hy.1
    · have e := (chart_periodic d (y-t)).1
      change d.chart.C (y-t+t) = _ at e
      rw [sub_add_cancel] at e
      rw [← e,hy.2.1,(chart_periodic d x).1]
    · rw [← dist_add_right _ _ t,sub_add_cancel,← (chart_periodic d x).2]
      exact hy.2.2
  unfold lifted
  rw [dite_eq_right no,dite_eq_right h,(chart_periodic d x).2]

def Twists (P : Plane → Plane) (σ c : ℝ) (x : Plane) :=
  x ∈ strip d ∧ branch d P x (lifted d P x) ∧ AnalyticAt ℝ (lifted d P) x ∧
    c < σ * deriv (fun t => (lifted d P (x.1,t)).1) x.2

theorem glue {σ c : ℝ} (hx : x ∈ strip d) (r : ContinuousAt d.chart.R x)
    (h : LocalTwist (strip d) d.chart.C d.chart.R P σ c x) :
    Twists d P σ c x := by
  obtain ⟨H,a,eq,m,near,tw⟩ := h
  have e : lifted d P =ᶠ[𝓝 x] H := by
    filter_upwards [eq,a.continuousAt.eventually ((strip_open d).eventually_mem m),
      (a.continuousAt.dist r).eventually (gt_mem_nhds near)] with y ey my ny
    exact lifted_eq d ⟨my,ey,ny⟩
  have vert : Tendsto (fun t => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ev : (fun t => (lifted d P (x.1,t)).1) =ᶠ[𝓝 x.2] fun t => (H (x.1,t)).1 :=
    (vert.eventually e).mono fun _ k => congrArg Prod.fst k
  refine ⟨hx,?_,a.congr e.symm,by rwa [ev.deriv_eq]⟩
  rw [e.self_of_nhds]
  exact ⟨m,eq.self_of_nhds,near⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
