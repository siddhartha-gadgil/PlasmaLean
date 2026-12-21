/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyData


/-! # Complex scalar germs for real analytic Cauchy data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

theorem lift_scalar {f : Plane → ℝ} {x : Plane} (h : AnalyticAt ℝ f x) :
    ∃ F : Angles → ℂ, AnalyticAt ℂ F (embedPoint x) ∧
      ∀ᶠ y in 𝓝 x, F (embedPoint y) = (f y : ℂ) := by
  obtain ⟨r,pr,F,patch,an⟩ := local_analytic_patch h
  have c : Continuous embedPoint := by unfold embedPoint; fun_prop
  exact ⟨F,an,((c.tendsto x).eventually (ball_mem_nhds _ pr)).mono patch.eq⟩

end PlasmaLean.Circular.Construction.Flow.Cauchy
