/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPlasmaPaths

/-! # Assembly of the three mapped energy steps and their quadratic limit -/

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

theorem assemble_bulk {γ μ L a b c : ℝ} {r t u : ℝ → RegionStep γ}
    (zero : ∀ᶠ s in 𝓝[≠] (0:ℝ), (u s).p = 0)
    (f : Tendsto (fun s => (r s).bulk μ / s^2) (𝓝[≠] 0) (𝓝 a))
    (g : Tendsto (fun s => (t s).bulk μ / s^2) (𝓝[≠] 0) (𝓝 b))
    (h : Tendsto (fun s => (u s).bulk μ / s^2) (𝓝[≠] 0) (𝓝 c)) :
    ∃ w : ℝ → ThreeRegions γ, (∀ s, (w s).core = r s) ∧ (∀ s, (w s).shell = t s) ∧
      (∀ᶠ s in 𝓝[≠] (0:ℝ), (w s).vacuum = u s) ∧
      Tendsto (fun s => (w s).bulk L μ / s^2) (𝓝[≠] 0)
        (𝓝 (((2*π)⁻¹)^2 * (a+b+c) / L^2)) := by
  obtain ⟨s₀,ok⟩ := zero.exists
  let w := fun s => if hs : (u s).p = 0 then (⟨r s,t s,u s,hs⟩ : ThreeRegions γ)
    else ⟨r s,t s,u s₀,ok⟩
  have i (s) : (w s).core = r s := by unfold w; split <;> rfl
  have o (s) : (w s).shell = t s := by unfold w; split <;> rfl
  have e : ∀ᶠ s in 𝓝[≠] (0:ℝ), (w s).vacuum = u s := by
    filter_upwards [zero] with s hs
    simp [w,hs]
  refine ⟨w,i,o,e,?_⟩
  apply ((((f.add g).add h).const_mul (((2*π)⁻¹)^2)).div_const (L^2)).congr'
  filter_upwards [e] with s hs
  simp only [ThreeRegions.bulk,i,o,hs]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
