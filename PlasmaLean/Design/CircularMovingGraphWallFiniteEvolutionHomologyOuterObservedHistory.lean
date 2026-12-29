/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedSpeed

/-! # Observed shape histories need no regular parametrization hypothesis -/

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


include u

theorem unique (a : MotionOn v W m I) (ht : t ∈ I) (h : Observed v m t d) :
    params (core v.S v.w) m.gap t = d := by
  obtain ⟨r,b⟩ := (observed u a ht).mp h
  exact (recover u a ht b r).1

theorem history (k : IsCompact I) (a : MotionOn v W m I) (l : Launch m) (z : 0 ∈ I)
    (h : ∀ s ∈ I, ∃ d, Observed v m s d) :
    ∃ g : ℝ → ℝ × Space, ContDiff ℝ 2 g ∧ g 0 = 0 ∧ (∀ s, 0 < 1+(g s).1) ∧
      (∀ s ∈ I, Shape v m s (g s)) ∧ (∀ s ∈ I, Observed v m s (g s)) ∧
      ∀ s ∈ I, ∀ d, Observed v m s d → g s = d := by
  let f := params (core v.S v.w) m.gap
  have i (s) (hs : s ∈ I) : ContDiffAt ℝ 2 f s ∧ 0 < 1+(f s).1 := by
    obtain ⟨d,b⟩ := h _ hs
    obtain ⟨q,e⟩ := (observed u a hs).mp b
    obtain ⟨y,w⟩ := recover u a hs e q
    exact ⟨w,(show f s = d from y).symm ▸ q⟩
  obtain ⟨g,c,j,e⟩ := extend k i
  have r (s) (hs : s ∈ I) (d) (x : Observed v m s d) : g s = d :=
    (e _ hs).self_of_nhds.trans (unique u a hs x)
  have b (s) (hs : s ∈ I) : Observed v m s (g s) := by
    obtain ⟨d,x⟩ := h _ hs
    rw [r _ hs d x]
    exact x
  refine ⟨g,c,r _ z _ ?_,j,fun _ hs => ((observed u a hs).mp (b _ hs)).2,b,r⟩
  apply (observed u a z).mpr
  refine ⟨by simp,?_⟩
  rw [Shape,l.2.2]
  exact EqOn.image_eq (by intro x _; simp [Outer.Affine.move])

def signed (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (m : Paths) (p γ t : ℝ) (d : ℝ × Space) (y : Plane) :=
  let x := Forms.torusMap v.S v.w y
  difference v.G m.shell p γ t d x *
    (t * ⟪spatialVelocity m.shell t (move d x),movedNormal Ψ o y⟫)

theorem observed_necessary (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ s ∈ I, ∃ d, Observed v m s d) (ht : t ∈ I) (e : Observed v m t d) (n : d ≠ 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, s*t ∈ I ∧ ∃ b, Observed v m (s*t) b ∧
      ∃ y, 0 < signed Ψ o v m (μ*q) γ (s*t) b y := by
  have s := hn.ordConnected.uIcc_subset z ht
  have w' := solution_on w s
  obtain ⟨g,c,b,j,l,r,q⟩ := history u isCompact_uIcc w'.motion w.launch left_mem_uIcc
    (fun _ i => h _ (s i))
  have x : g t ≠ 0 := (q _ right_mem_uIcc _ e).symm ▸ n
  have t₀ : 0 ≠ t := fun y => x (y ▸ b)
  obtain ⟨a,h₀,k,_,y,f⟩ := necessary u pm pq p₀ w' isPreconnected_uIcc left_mem_uIcc
    c b l right_mem_uIcc x
  refine ⟨a,h₀,s k,g (a*t),r _ k,y,?_⟩
  unfold signed
  dsimp only
  rw [observed_speed u w'.motion k (uniqueDiffOn_uIcc t₀ _ k) c j r y]
  exact f

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
