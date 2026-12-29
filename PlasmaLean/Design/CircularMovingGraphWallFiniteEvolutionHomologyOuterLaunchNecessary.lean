/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLoad

/-! # An initial compatibility inequality for arbitrary subsequent sheet motion -/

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


def volumeRate (D : Set Space) (B V : Space → Space) (p : ℝ) :=
  ∫ x in D, Material.contract (stressRate (B x) p (fderiv ℝ V x)) (fderiv ℝ V x)

def response (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (U V : Space → Space) (μ p q γ : ℝ) :=
  volumeRate (core v.R v.z) v.F V (μ*(p-q)) +
  volumeRate (core v.S v.w \ core v.R v.z) v.G V (μ*0) +
  sheet Ψ o (loadRate v.G U V (μ*q) γ) V

theorem bulk_eq {E : Set Space} {Q : ℝ → Space ≃ₜ Space}
    (a : Extension E W Q V R) (k : ContDiff ℝ 1 V) (o : IsOpen E)
    (m : D ⊆ E) (e : MeasurableSet D) (B : Space → Space) (μ p : ℝ) :
    bulk D B R μ p 0 = volumeRate D B V (μ*p) := by
  apply setIntegral_congr_fun e
  intro x hx
  dsimp only
  rw [initial_stress a.regular a.base (fun t => Gap.positive (a.charts t) x),
    Fdot_eq a.regular,a.gradient o k (subset_closure (m hx))]

include u

theorem response_eq (w : Solution v H W μ p q ρ σ γ m I)
    (a : Extension (core v.S v.w) W m.shell V R) (c : ContDiff ℝ 1 V) :
    work Ψ o v m R μ p q γ 0 = response Ψ o v (Material.velocity m.shell 0) V μ p q γ := by
  rw [work,response,bulk_eq a c v.dom.oo (subset_closure.trans v.nested) (inner_side v).md,
    bulk_eq a c v.dom.oo sdiff_subset (middle_side u).md]
  congr 1
  apply flux_eq u.reg
  intro x hx
  rw [u.last] at hx
  have e := (Faces.last u).subset hx
  have k := ((shell_face v.dom.oi v.dom.oo v.nested).subset e).1
  obtain ⟨Ω,b,l,i⟩ := (middle_side u).ext
  dsimp only
  rw [a.load v.dom.oo c w.motion.shell w.launch.2.1 (i.contDiffAt (b.mem_nhds (l k)))
    (frontier_subset_closure e),a.initial (frontier_subset_closure e)]

/-- Necessary compatibility at launch. No later shape, acceleration or
velocity is prescribed. Every smooth extension of the initial normal
speed must satisfy the inequality, including extensions with arbitrary
tangential components on the sheet. -/
theorem necessary (pm : 0 ≤ μ) (pq : q ≤ p)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 V) (h : Normal Ψ o m.shell V) :
    budget Ψ o V ≤ response Ψ o v (Material.velocity m.shell 0) V μ p q γ := by
  obtain ⟨R,a⟩ := extension u w.motion w.launch c h
  rw [← response_eq u w a (c.of_le (by norm_num))]
  exact price_bound u a w hn z pm pq n

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
