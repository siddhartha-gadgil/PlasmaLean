/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitMeasure

/-! # Strong local momentum observations for bounded sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {P : Parameters} {s : Sensors} {R : ℝ} {U : ℕ → X → Mild.Cell} {u : X → Mild.Cell}
    {ψ : X → Flight.Species.Momentum → ℝ}

variable [IsFiniteMeasure σ]

/-- Bounded a.e. convergence on a fixed stop upgrades to strong local
convergence of every variable test. -/
theorem LabTest.strong (h : LabTest σ ψ) (i : ∀ n, AEStronglyMeasurable (U n) σ)
    (j : AEStronglyMeasurable u σ) {M : ℝ}
    (a : ∀ n, ∀ᵐ x ∂σ, Box M (U n x)) (b : ∀ᵐ x ∂σ, Box M (u x))
    (g : ∀ n, ∀ᵐ x ∂σ, ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) R → U n x y = 0)
    (k : ∀ᵐ x ∂σ, ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) R → u x y = 0)
    (q : ∀ᵐ x ∂σ, Tendsto (fun n => integralTest (ψ x) (U n x)) atTop
      (𝓝 (integralTest (ψ x) (u x)))) :
    StrongScalar σ (fun n x => integralTest (ψ x) (U n x))
      (fun x => integralTest (ψ x) (u x)) := by
  obtain ⟨C,_,e⟩ := h.localBound R
  refine StrongScalar.of_ae (fun n => h.measured_stop (i n) (g n)) (h.measured_stop j k)
    (abs_nonneg (μ.real (allSlots R) * (M*C))) ?_ ?_ q
  · intro n
    filter_upwards [a n,g n,e] with x l t w
    exact (integralTest_bound l t w).trans (le_abs_self _)
  filter_upwards [b,k,e] with x l t w
  exact (integralTest_bound l t w).trans (le_abs_self _)

namespace RegionalLimit

/-- Strong momentum observations of the base six-species state. -/
theorem whole (h : RegionalLimit σ P s R U u) (d : LabTest σ ψ) :
    StrongScalar σ (fun n x => integralTest (ψ x) (U n x))
      (fun x => integralTest (ψ x) (u x)) :=
  d.strong h.seq h.limit
    (fun n => (h.states.1 n).mono fun _ l => l.box) (h.states.2.mono fun _ l => l.box)
    (fun n => (h.states.1 n).mono fun _ l => l.support) (h.states.2.mono fun _ l => l.support)
    (h.cells.mono fun x c => c.whole (d.slot x))


/-- A local admissible source inherits the strong conclusion as soon as
its weak test has the corresponding a.e. limit on the physical cells. -/
theorem source (h : RegionalLimit σ P s R U u) (d : LabTest σ ψ)
    {τ : X → ℝ} (m : AEStronglyMeasurable τ σ)
    {q : Fin 6 → ℝ} {ρ N L : ℝ} {G : ℝ → Mild.Cell → Mild.Cell}
    (a : SourceTerm q ρ N L G)
    (w : ∀ᵐ x ∂σ, Reading (fun n => U n x) (u x)
      (fun z => integralTest (ψ x) (G (τ x) z))) :
    StrongScalar σ (fun n x => integralTest (ψ x) (G (τ x) (U n x)))
      (fun x => integralTest (ψ x) (G (τ x) (u x))) := by
  have k (x : X) {z : Mild.Cell} (l : StoppedCell P s R z) :
      ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) (max R L) → G (τ x) z y = 0 := by
    apply a.reach (τ x) _ (le_max_right _ _)
    filter_upwards [l.support] with y i j
    exact i (fun e => j (closedBall_subset_closedBall (le_max_left _ _) e))
  exact d.strong (fun n => a.joint.comp_aestronglyMeasurable (m.prodMk (h.seq n)))
    (a.joint.comp_aestronglyMeasurable (m.prodMk h.limit))
    (fun n => (h.states.1 n).mono fun x l => a.box (τ x) l.box)
    (h.states.2.mono fun x l => a.box (τ x) l.box)
    (fun n => (h.states.1 n).mono fun x l => k x l)
    (h.states.2.mono fun x l => k x l) w

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
