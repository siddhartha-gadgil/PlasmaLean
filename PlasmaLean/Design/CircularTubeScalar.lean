/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeBounds
public import PlasmaLean.Design.CircularGermExtension

/-! # Periodic scalar extensions with prescribed values on the whole real plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

theorem scalar_extension (b : Plane → ℝ) (per : Function.Periodic b ((2*π,0):Plane)) :
    ∃ f : Angles → ℂ, Function.Periodic f ((2*π,0):Angles) ∧
      (∀ x, f (embedPoint x) = (b x : ℂ)) ∧
      ∀ x, AnalyticAt ℝ b x → AnalyticAt ℂ f (embedPoint x) := by
  classical
  let f := fun z : Angles =>
    if RealPair z then (b (z.1.re,z.2.re) : ℂ) else complexify b z
  have real (x : Plane) : f (embedPoint x) = (b x : ℂ) := by
    simp [f,RealPair,embedPoint]
  refine ⟨f,?_,real,?_⟩
  · intro z
    have shift : RealPair (z+((2*π,0):Angles)) ↔ RealPair z := by simp [RealPair]
    unfold f
    rw [if_congr shift rfl rfl]
    split
    · simpa using congrArg Complex.ofReal (per (z.1.re,z.2.re))
    · simpa [embedPoint] using complexify_period (h := b) (a := ((2*π,0):Plane)) per z
  intro x ha
  obtain ⟨r,pr,F,p,an⟩ := local_analytic_patch ha
  apply an.congr
  filter_upwards [ball_mem_nhds (embedPoint x) pr] with z hz
  by_cases re : RealPair z
  · rw [re.embed] at hz ⊢
    rw [p.eq _ hz,real]
  · simpa [f,re] using (p.agree hz).symm

end PlasmaLean.Circular.Construction.Flow.RotationSeries
