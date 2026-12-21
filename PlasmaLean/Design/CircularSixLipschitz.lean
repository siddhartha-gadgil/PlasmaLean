/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixPin

/-! # A Lipschitz family of analytic lifts with fixed angular origin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open RotationSeries

theorem strip_lipschitz {T : Plane → Plane} {ρ : Plane → ℝ} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ : ℝ} (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    (prep : PreparedGraph (band f r) T ρ H (f ∘ H) Ω)
    (hit : IntersectionData T H (f ∘ H)) (pg : 0 < γ) :
    ∃ b D ε δ : ℝ, 0 < b ∧ 0 < D ∧ 0 < ε ∧ 0 < δ ∧
      let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ CoilControl.retained γ 6}
      ∃ (Y : ℝ → ℂ → Angles) (s : ℝ → ℝ),
        (∀ ω ∈ U, StripLift T H (f ∘ H) ω ε b (Y ω) ∧ (traceReal (Y ω) (s ω)).1 = 0) ∧
        ∀ ω ∈ U, ∀ ν ∈ U, ∀ z : ℂ, |z.im| < b →
          ‖Y ν (z+s ν) - Y ω (z+s ω)‖ ≤ D*|ν-ω| := by
  obtain ⟨b,D,ε,A,pa,pb,pD,pe,ev⟩ := compare_pair af pf ah dh low pc pr dt tw prep hit pg
  obtain ⟨δ,pδ,near⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨b,(8*A+1)*D,ε,δ,pb,by positivity,pe,pδ,?_⟩
  intro U
  have dist' {ω ν : ℝ} (x : ω ∈ U) (y : ν ∈ U) : dist (ω,ν) (Ω,Ω) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨x.1,y.1⟩
  have get (ω) (x : ω ∈ U) : ∃ (Y : ℂ → Angles) (s : ℝ),
      StripLift T H (f ∘ H) ω ε b Y ∧ (traceReal Y s).1 = 0 ∧
      ∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A := by
    obtain ⟨Y,l,sl⟩ := (near (dist' x x) x.2 x.2).1
    obtain ⟨s,hs⟩ := degree_one two_pi_pos l.1.1.continuous.fst
      (fun t => congrArg Prod.fst (l.1.2.1 t)) 0
    exact ⟨Y,s,l,hs,sl⟩
  choose! Y s l hs sl using get
  refine ⟨Y,s,fun ω x => ⟨l ω x,hs ω x⟩,?_⟩
  intro ω x ν y z hz
  obtain ⟨v,bd⟩ := (near (dist' x y) x.2 y.2).2.2 _ _ (l ω x) (l ν y)
  rw [mul_assoc]
  exact pin (l ν y) pb pa (sl ν y) (hs ω x) (hs ν y) bd z hz

end Persist

end PlasmaLean.Circular.Construction.Flow
