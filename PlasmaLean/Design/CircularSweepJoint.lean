/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixOrdered

/-! # Joint analyticity of the perturbed trajectory in launch point and time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open Vacuum

variable {V : Set Space} {B : Space → Space}

theorem sweep_joint {y : Plane → ℝ → Plane} {z₀ : Plane} {t₀ : ℝ}
    (vac : VacuumField V B)
    (family : ∀ᶠ z in 𝓝 z₀, y z 0 = z ∧ ∀ t ∈ Icc (-(2*π)) (2*π),
      HasDerivAt (y z) (speedOf B t (y z t)) t ∧ point (t,y z t) ∈ V ∧
        0 < angular t (B (point (t,y z t)))) (ht : |t₀| < 2*π) :
    AnalyticAt ℝ (fun q : Plane × ℝ => y q.1 q.2) (z₀,t₀) := by
  have step : ∀ᶠ z in 𝓝 z₀, y z 0 = z ∧ Picard.Tracks (speedOf B) (y z) (-(2*π)) (2*π) := by
    filter_upwards [family] with z hz
    refine ⟨hz.1,fun t h => ?_⟩
    obtain ⟨dy,mem,pos⟩ := hz.2 t h
    exact ⟨dy,speed_analytic vac mem pos⟩
  have joint := Picard.joint ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩ step t₀ (abs_lt.mp ht)
  exact joint.comp (x := (z₀,t₀)) (f := fun q : Plane × ℝ => (q.2,q.1))
    (analyticAt_snd.prod analyticAt_fst)

end PlasmaLean.Circular.Construction.Flow.Persist
