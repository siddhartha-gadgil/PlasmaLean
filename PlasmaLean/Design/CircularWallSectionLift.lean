/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSectionLocal

/-! # Gluing a physical return near a periodic section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist Metric

theorem section_lift {C F : Plane → Plane} {Ω : ℝ}
    (per : Function.Periodic C ((2*π,0):Plane))
    (an : ∀ t, AnalyticAt ℝ C (t,0)) (nz : ∀ t, (fderiv ℝ C (t,0)).det ≠ 0)
    (af : ∀ t, AnalyticAt ℝ F (C (t,0))) (eq : ∀ t, F (C (t,0)) = C (t+Ω,0)) :
    ∃ G : Plane → Plane, degree G ∧ (∀ t, G (t,0) = (t+Ω,0)) ∧
      ∀ t : ℝ, AnalyticAt ℝ G (t,0) ∧ ∀ᶠ y in 𝓝 ((t,0):Plane), C (G y) = F (C y) := by
  classical
  obtain ⟨d,pd,inj⟩ := section_inj per an nz
  let A := fun y : Plane => ((y.1+Ω,0):Plane)
  let W := fun y u : Plane => ‖u‖ < d ∧ C (A y+u) = F (C y)
  let U := fun y => if ex : ∃ u, W y u then ex.choose else 0
  let G := fun y => A y+U y
  have unique (y z : Plane) (hy : z ∈ ball (A y) d) (e : C z = F (C y)) : G y = z := by
    have ex : ∃ u, W y u := ⟨z-A y,by simpa [mem_ball,dist_eq_norm] using hy,by rwa [add_sub_cancel]⟩
    unfold G U
    rw [dite_eq_left ex]
    exact inj (y.1+Ω) (by simpa [A,mem_ball,dist_eq_norm] using ex.choose_spec.1) hy
      (ex.choose_spec.2.trans e.symm)
  refine ⟨G,?_,fun t => unique (t,0) _ (mem_ball_self pd) (eq t).symm,?_⟩
  · intro y
    let k := ((2*π,0):Plane)
    have shift : A (y+k) = A y+k := by ext <;> simp [A,k]; ring
    have e : W (y+k) = W y := by
      funext u
      unfold W
      rw [shift,add_right_comm,per,per]
    change G (y+k) = G y+k
    unfold G U
    rw [e,shift,add_right_comm]
  intro t
  obtain ⟨D,ad,left,right⟩ := inverse_chart (an (t+Ω)) (nz _)
  rw [← eq] at ad right
  have loc := ad.comp (f := F ∘ C) ((af t).comp (an t))
  have near : ∀ᶠ y in 𝓝 ((t,0):Plane), (D ∘ F ∘ C) y ∈ ball (A y) d := by
    have c := loc.continuousAt.dist (show ContinuousAt A (t,0) from by unfold A; fun_prop)
    exact c.eventually (gt_mem_nhds (by
      simp only [Function.comp_apply,eq,left.self_of_nhds]
      exact (show dist ((t+Ω,0):Plane) (t+Ω,0) < d by simpa)))
  have law := ((af t).comp (an t)).continuousAt.eventually right
  have same : G =ᶠ[𝓝 ((t,0):Plane)] D ∘ F ∘ C := by
    filter_upwards [near,law] with y m e
    exact unique _ _ m e
  exact ⟨loc.congr same.symm,by
    filter_upwards [same,law] with y h e
    rw [h]; exact e⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
