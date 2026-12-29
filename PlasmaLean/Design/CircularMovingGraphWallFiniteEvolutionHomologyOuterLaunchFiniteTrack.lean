/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteFrame

/-! # Vacuum transport to the actual collar and fixed innermost region -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space}

def moving (Q : ℝ → Space ≃ₜ Space) : Paths :=
  ⟨fun _ => Homeomorph.refl _,Q,Q⟩

theorem SmoothClock.admissible (a : SmoothClock W R) (t : ℝ) :
    Chart W (displacement R t) (R t) := by
  obtain ⟨V,b⟩ := a.chart t
  rwa [show displacement R t = V by funext x; simp [displacement,b.chart] ]

include u

theorem motion_on (a : CollarMotion (shellCollar u Ω) W Q) (I : Set ℝ) :
    MotionOn v W (moving Q) I := by
  have r : Regular (moving Q).inner := contDiff_snd
  refine ⟨r,a.regular,a.regular,?_,fun t _ x _ => a.positive t x,
    fun t _ => a.chart t,?_,fun _ _ => rfl⟩
  · intro t _ x _
    simp [moving,Material.J,Material.F,Homeomorph.refl,ContinuousLinearMap.det]
  intro t _
  obtain ⟨K,_,k,j⟩ := a.support
  apply Set.image_congr
  intro x hx
  have h : x ∉ tsupport (displacement Q t) := fun f => (k (j _ f)).2 (subset_closure hx)
  have i := image_eq_zero_of_notMem_tsupport h
  change Q t x - x = 0 at i
  exact (sub_eq_zero.mp i).symm

theorem motion_track (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (w : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Track (core v.S v.w) W (Q t) (R t) := by
  obtain ⟨δ,d,h⟩ := Metric.eventually_nhds_iff.mp w
  filter_upwards [ball_mem_nhds (0:ℝ) d] with t ht
  apply Outer.history (B:=displacement R) v.dom.oo b.regular a.regular
    (a.initial.trans b.initial.symm) b.chart
  intro s hs
  have k : dist (s*t) 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt (by simpa [mem_ball] using ht)
  refine ⟨a.admissible _,?_⟩
  rw [← Faces.last u,← u.last]
  apply Set.image_congr
  rintro _ ⟨y,rfl⟩
  exact (h k y).symm

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
