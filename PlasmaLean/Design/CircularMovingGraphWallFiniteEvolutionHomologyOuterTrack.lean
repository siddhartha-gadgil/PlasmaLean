/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPeriod

/-! # Invariance of the nonlinear vacuum equilibrium under the relative homotopy -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {Φ χ : Space ≃ₜ Space} {L₀ : Space → Space}


variable (e : Track (core v.S v.w) W Φ χ) (f : Chart W V Φ) (g : Chart W X χ)
include u e f g

theorem Track.moments (test : ClosedTest (closure (Φ '' (W \ core v.S v.w))) Y) :
    (∫ x in Φ '' (W \ core v.S v.w), ⟪pushField Φ (H+v.correction.Y) x,Y x⟫) =
    (∫ x in χ '' (W \ core v.S v.w), ⟪pushField χ (H+v.correction.Y) x,Y x⟫) := by
  have s := outer_side u
  obtain ⟨Ω,a,b,h,closed⟩ := test
  obtain ⟨L,l,_,j⟩ := cut_regular (moved_compact Φ s.cp) a b (by norm_num) h
  obtain ⟨Ω',a',b',h'⟩ := s.ext
  obtain ⟨B,c,_,j'⟩ := cut_regular s.cp a' b' (by norm_num) h'
  have i : EqOn L Y (Φ '' (W \ core v.S v.w)) :=
    fun x hx => (j x (subset_closure hx)).eq_of_nhds
  have d : EqOn B (H+v.correction.Y) (W \ core v.S v.w) :=
    fun x hx => (j' x (subset_closure hx)).eq_of_nhds
  have q := Track.period u e l c d (fun x hx => by
    rw [fieldCurl,(j x (subset_closure hx)).fderiv_eq]
    exact closed x (b (subset_closure hx)))
  have k := push s.md f i d
  rw [e.gap] at i
  exact k.trans (q.trans (push s.md g i d).symm)

theorem Track.static (j : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) χ Y) :
    Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [e.gap]
    exact j.flux.1
  · intro A k
    have i := (Track.moments u e f g k).symm
    apply Eq.trans _ i
    rw [e.gap] at k ⊢
    exact j.flux.2 A k
  rw [e.gap]
  exact j.orth

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
