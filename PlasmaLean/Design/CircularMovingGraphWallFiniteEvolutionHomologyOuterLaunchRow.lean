/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchIntegrate

/-! # The leading surface cost depends only on the physical normal speed -/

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
variable {d : ℝ × Space}


def trace (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) (y : Plane) :=
  ⟪V (movedPoint Ψ o y),movedNormal Ψ o y⟫

def budget (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) :=
  weightedRow o (trace Ψ o V) (trace Ψ o V)

def average (R : ℝ → Space ≃ₜ Space) : ℝ → Space → Space :=
  secant (fun t => R t)

theorem budget_cont (r : RegularMove Ψ) (o : CurvedFace) (c : Regular R) :
    ContinuousAt (fun t => budget Ψ o (average R t)) 0 := by
  have q : Continuous (fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)) :=
    continuous_fst.prodMk ((r.point_smooth _).continuous.comp continuous_snd)
  have h : ContDiff ℝ 1 (Function.uncurry (fun t => ⇑(R t))) := c.of_le (by norm_num)
  unfold budget weightedRow
  apply continuous_cell
  intro y
  have j : Tendsto (fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)) (𝓝 ((0:ℝ),y))
      (𝓝 ((0:ℝ),movedPoint Ψ o y)) := q.continuousAt
  filter_upwards [j.eventually (secant_near h.contDiffAt)] with z d
  have f : ContinuousAt (fun z : ℝ × Plane => trace Ψ o (average R z.1) z.2) z :=
    (d.comp (f:=fun z : ℝ × Plane => (z.1,movedPoint Ψ o z.2)) q.continuousAt).inner ((r.normal_smooth _).continuous.comp continuous_snd).continuousAt
  exact (((o.area_smooth (n:=1)).continuous.comp continuous_snd).continuousAt.mul f).mul f

theorem budget_eq (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (z : R 0 = Homeomorph.refl _) (t : ℝ) :
    budget Ψ o (displacement R t) = budget Ψ o (average R t) * t^2 := by
  have e (x : Space) : displacement R t x = t • average R t x := by
    rw [average,secant_mul,z]
    rfl
  rw [budget,budget,weightedRow,weightedRow,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [trace,e,real_inner_smul_left]
  ring

theorem average_zero (R : ℝ → Space ≃ₜ Space) : average R 0 = Material.velocity R 0 := by
  funext x
  rw [average,secant,dslope_same]
  rfl

include u

theorem Extension.budget (a : Extension (core v.S v.w) W m.shell V R) :
    LaunchTest.budget Ψ o (average R 0) = LaunchTest.budget Ψ o V := by
  rw [average_zero]
  have h : trace Ψ o (Material.velocity R 0) = trace Ψ o V := by
    ext1 y
    rw [trace,trace,u.last,a.initial (frontier_subset_closure ((Faces.last u).subset (mem_range_self y)))]
  rw [LaunchTest.budget,LaunchTest.budget,h]

omit u in
theorem Extension.test (a : Extension (core v.S v.w) W m.shell V R) (t : ℝ) :
    WallMotion i o Ψ W (trace Ψ i (displacement R t)) (trace Ψ o (displacement R t))
      (displacement R t) (displacement R t) (displacement R t) := by
  have c := (a.smooth t).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  exact ⟨c,c,c,a.support t,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
