/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeBounds
public import PlasmaLean.Design.CircularGermUnique

/-! # Local uniqueness for analytic extensions of real identities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

theorem real_identity {f : Angles → ℂ} {x : Plane} (a : AnalyticAt ℂ f (embedPoint x))
    (z : ∀ᶠ y in 𝓝 x, f (embedPoint y) = 0) : ∀ᶠ y in 𝓝 (embedPoint x), f y = 0 := by
  obtain ⟨r,pr,hr⟩ := nhds_basis_ball.mem_iff.mp a.eventually_analyticAt
  obtain ⟨s,ps,hs⟩ := nhds_basis_ball.mem_iff.mp z
  filter_upwards [ball_mem_nhds (embedPoint x) pr,ball_mem_nhds (embedPoint x) ps] with y hy hys
  refine ball_unique (f := f) (g := fun _ => 0)
    (fun _ h => (hr h).differentiableAt) (fun _ _ => differentiableAt_const _) ?_ hy hys
  intro u _ hu
  apply hs
  rwa [mem_ball,embed_dist] at hu

end PlasmaLean.Circular.Construction.Flow.RotationSeries
