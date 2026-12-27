/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPhysical
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundScaled
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundSmooth

/-! # Solving the coupled smoothed equation after the physical launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


open GraphMetric RelBackground Kernel.Local.Reaction

variable {e P P₀ R σ T d L : ℝ} {b : Parameters} {w : Total}
    {x₀ : MaxwellGroup.State} {G : ℝ → Cell → Cell} {θ : Activation 1}
    {H : Space → Space}

def Prepared (e M P R : ℝ) (w : Total) (x₀ : MaxwellGroup.State) : Prop :=
  Start (charges e) M P R w ∧ RealState x₀ ∧
    ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence x₀ φ ψ = 0

theorem enlarge_start {q : Fin 6 → ℝ} {M : ℝ} (z : Start q M P₀ R w) (j : P₀ ≤ P) :
    Start q M P R w := by
  refine { z with momentum := ?_ }
  filter_upwards [z.momentum] with x h n
  exact h (fun a => n (closedBall_subset_closedBall j a))

def Runs (a : Source (charges e) T (b.loss+σ) b.A d P (combined b θ G))
    (p : 0 ≤ T) (H : Space → Space) (R : ℝ) (w : Total) (x₀ : MaxwellGroup.State) :=
  ∀ k : MaxwellGroup.Kernel, ∃ D : Field, (∀ t x, D.val t x = ∫ y, k.f (x-y) • H y) ∧
    ∀ rate : Fin 6 → ℝ → ℝ, ∀ h : ∀ i, Measurable (rate i), ∀ δ > 0, ∃ u f,
      Pulse a h masses masses_pos k p D δ R w x₀ u f ∧
        ∀ t ∈ Icc 0 T, ∀ᵐ x, ∀ᵐ y ∂Species.μ,
          a.net h δ t (f t) (x,y) =
            actual b θ σ G t (atPoint (f t) x) y + diffusion rate δ (f t) x y

theorem run_prepared (a : Source (charges e) T (b.loss+σ) b.A d P (combined b θ G))
    (p : 0 ≤ T) (h : MemLp H 2 volume) (j : P₀ ≤ P)
    (z : Prepared e b.A P₀ R w x₀) : Runs a p H R w x₀ := by
  intro k
  refine ⟨RelBackground.incident h k,incident_convolution h k,?_⟩
  intro rate g δ d
  obtain ⟨u,f,v⟩ := a.pulse g masses masses_pos k p (RelBackground.incident h k) d
    (enlarge_start z.1 j) z.2.1 z.2.2
  exact ⟨u,f,v,Pulse.physical b θ v⟩

theorem combined_source (e : ℝ) (b : Parameters) (a : 0 < b.A) (θ : Activation 1)
    {B U : ℝ} (z : SourceTerm (charges e) σ B U G) (T P₀ : ℝ) :
    ∃ N P, P₀ ≤ P ∧ Nonempty (Source (charges e) T (b.loss+σ) b.A N P (combined b θ G)) := by
  obtain ⟨N,Q,⟨v⟩⟩ := reaction_term b θ e
  exact ⟨N+B,max P₀ (max Q U),le_max_left _ _,
    ⟨(v.add z).source a T (le_max_right _ _)⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
