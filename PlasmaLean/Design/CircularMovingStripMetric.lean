/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStripLaunch

/-! # Realization of metrics in the normalized analytic family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries


def stripSurface (d : SectionWitness F R z ι) (B : Space → Space) (Y : ℝ → ℂ → Angles)
    (y : ℝ) : Map3 :=
  sweptMap B (d.chart.C ∘ traceReal (Y (offset d y))) (offset d y) d.k

theorem PinnedLaunches.physical {γ b D δ : ℝ} {Y : ℝ → ℂ → Angles}
    (pin : PinnedLaunches d V B f H r σ τ x β γ b D δ Y) :
    let K := stripSurface d B Y
    K x = sweptMap B (d.chart.C ∘ fun t => (H t,f (H t))) (offset d x) d.k ∧
      (∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → Nonempty (MarkedSeed (K y) (B ∘ K y) y β)) ∧
      (∀ ξ : ℝ, 0 < ξ → ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → 0 < -(τ*σ)*(y-x) →
        C1Move (K x) (K y) ξ ∧ Disjoint (range (K y)) (closure (core R z))) ∧
      ∀ {t m M δ : ℝ} (S : ℝ → MetricSheet t m M β),
      (∀ᶠ y in 𝓝 x, y ∈ threeWindow γ δ x → 0 < -(τ*σ)*(y-x) →
        (S y).g = induced (K y) (B ∘ K y)) →
      ∀ᶠ y in 𝓝 x, y ∈ threeWindow γ δ x → 0 < -(τ*σ)*(y-x) →
        OuterRealization (S y) R z V B y := by
  intro K
  have get := pin.2
  refine ⟨?_,?_,?_,?_⟩
  · have eq : traceReal (Y (offset d x)) = fun t => (H t,f (H t)) := funext pin.1.1
    simp only [K,stripSurface,eq]
  · filter_upwards [get 1 one_pos] with y hy
    exact fun fy => (hy fy).1.2
  · intro ξ px
    filter_upwards [get ξ px] with y hy
    intro fy side
    obtain ⟨move,_,dis⟩ := (hy fy).2 side
    exact ⟨move,dis⟩
  · intro t m M δ S fit
    filter_upwards [get 1 one_pos,fit] with y hy eq
    intro fy side
    exact (hy fy.1).1.outer ((hy fy.1).2 side).2.1 ((hy fy.1).2 side).2.2 _ (eq fy side)


end Persist
end PlasmaLean.Circular.Construction.Flow
