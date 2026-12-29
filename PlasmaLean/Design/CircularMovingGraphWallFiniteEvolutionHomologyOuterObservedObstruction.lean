/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedHistory

/-! # Observable affine obstruction with arbitrary particle slip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def observed_power (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (m : Paths) (p γ t : ℝ) (d : ℝ × Space) :=
  ∫ y, let x := Forms.torusMap v.S v.w y
       (1+d.1)^2 * movedArea Ψ o y * difference v.G m.shell p γ t d x *
         ⟪spatialVelocity m.shell t (move d x),movedNormal Ψ o y⟫ ∂cellMeasure

include u

theorem observed_bound (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (k : IsCompact I) (h : ∀ s ∈ I, ∃ d, Observed v m s d) :
    ∃ δ > (0:ℝ), ∃ L > (0:ℝ), ∀ t ∈ I, ∀ d, Observed v m t d → d ≠ 0 →
      ∃ s ∈ Ioo (0:ℝ) 1, s*t ∈ I ∧ ∃ b, Observed v m (s*t) b ∧
        L * (min δ ‖d‖)^2 ≤ 2*t * observed_power Ψ o v m (μ*q) γ (s*t) b := by
  obtain ⟨g,c,b,j,l,r,e⟩ := history u k w.motion w.launch z h
  obtain ⟨δ,a,L,f,o₁⟩ := requirement u pm pq p₀ w hn z c b l
  refine ⟨δ,a,L,f,?_⟩
  intro t ht d ed nd
  have v₀ := e _ ht _ ed
  have x : g t ≠ 0 := v₀.symm ▸ nd
  have t₀ : 0 ≠ t := fun y => x (y ▸ b)
  obtain ⟨s,y,i,j₀,q⟩ := o₁ _ ht x
  refine ⟨s,y,i,g (s*t),r _ i,?_⟩
  rw [v₀] at q
  refine q.trans (le_of_eq ?_)
  congr 1
  apply integral_congr_ae
  filter_upwards with z₁
  dsimp only
  have k := differentiable_interval hn ⟨0,z,t,ht,t₀⟩ _ i
  rw [areaRate,u.last,discrepancy_eq _ _ _ _ _ _ _ j₀,observed_speed u w.motion i k c j r z₁]
  ring

variable (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
include pm pq p₀ w hn z

theorem observed_stationary
    (h : ∀ s ∈ I, ∃ d, Observed v m s d ∧ ∀ y, signed Ψ o v m (μ*q) γ s d y ≤ 0)
    (ht : t ∈ I) : Observed v m t 0 := by
  obtain ⟨d,i,_⟩ := h _ ht
  suffices d = 0 by rwa [← this]
  by_contra n
  obtain ⟨_,_,k,b,e,y,f⟩ := observed_necessary u pm pq p₀ w hn z
    (fun s r => (h _ r).imp fun _ a => a.1) ht i n
  obtain ⟨a,j,q⟩ := h _ k
  rw [(unique u w.motion k e).symm.trans (unique u w.motion k j)] at f
  exact f.not_ge (q _)

/-- Matching the homologous pressure at the observed points is enough,
without any assumption on their labels or on the normal derivative of
the shell map. -/
theorem observed_rigid
    (h : ∀ s ∈ I, ∃ d, Observed v m s d ∧
      ∀ x ∈ range (Forms.torusMap v.S v.w),
        pressure v.G m.shell (μ*q) γ s (move d x) = model v.G (1+d.1) (μ*q) γ x)
    (ht : t ∈ I) : m.shell t '' range (Forms.torusMap v.S v.w) = range (Forms.torusMap v.S v.w) := by
  have r : Observed v m t 0 := by
    apply observed_stationary u pm pq p₀ w hn z _ ht
    intro s hs
    obtain ⟨d,e,r⟩ := h _ hs
    refine ⟨d,e,fun y => ?_⟩
    simp [signed,difference,r _ (mem_range_self y)]
  rw [r.2,show move 0 = id by ext1 x; simp [Outer.Affine.move],image_id]

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
