/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStripLaunch

/-! # Arbitrarily thin shells for the normalized launch family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress CoilControl RotationSeries

theorem PinnedLaunches.thin {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    {V : Set Space} {B B₀ : Space → Space} {σ τ β x a ε : ℝ}
    {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}
    {γ b D δ : ℝ} {Y : ℝ → ℂ → Angles}
    (pin : PinnedLaunches d V B f H r σ τ x β γ b D δ Y)
    (br : MovingBranch d V B f H r σ τ x β)
    (o : IrrationalTorus p R z ι) (cc : ConfiningCore B₀ R z a ε)
    {O : Set Space} (op : IsOpen O) (sub : range (torusMap R z) ⊆ O) :
    let Z := fun y => d.chart.C ∘ traceReal (Y (offset d y))
    ∀ᶠ y in 𝓝 x, y ∈ retained γ 3 → 0 < -(τ*σ)*(y-x) →
      closure (core (sweepR B (Z y) (offset d y) d.k)
        (sweepZ B (Z y) (offset d y) d.k)) \ core R z ⊆ O ∧
      sweepRange B (Z y) (offset d y) d.k ⊆ O := by
  intro Z
  obtain ⟨ξ,pξ,dom⟩ := shell_domains o.in_domain o.2.2.2.2.1 br.1.1.2.2.2.2.1
    br.2.2.2.2.2.1 cc op sub
  have eq : traceReal (Y (offset d x)) = fun t => (H t,f (H t)) := funext pin.1.1
  filter_upwards [pin.2 ξ pξ] with y hy
  intro fy side
  obtain ⟨move,_,dis⟩ := (hy fy).2 side
  rw [eq] at move
  have h := (dom (hy fy).1.1.2.2.2.2.1 dis move).2 univ (subset_univ _)
  exact ⟨h.middle,fun _ hz => (h.outside hz).1⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
