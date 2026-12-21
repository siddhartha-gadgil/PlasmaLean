/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistComplex

/-! # A graph trace from a single intersection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open RotationSeries PlasmaLean.Circular.CoilControl.Newton

theorem hit_trace {P : Angles → Angles} {X : ℂ → Angles} {T : Plane → Plane}
    {H I : ℝ → ℝ} {a M : ℝ} (dh : Differentiable ℝ H) (di : Differentiable ℝ I)
    (deg : ∀ t, H (t+2*π) = H t + 2*π) (per : Function.Periodic I (2*π))
    (hi : ∀ t, I t ∈ Icc 1 5) (pa : 0 < a) (pm : 0 ≤ M)
    (low : ∀ t, a ≤ deriv H t) (up : ∀ t, |deriv I t| ≤ M)
    (real : ∀ t : ℝ, X t = embedPoint (H t,I t))
    (agree : ∀ q, P (embedPoint q) = embedPoint (T q))
    (hit : ∃ t u, T (H t,I t) = (H u,I u)) (Ω : ℝ) : GraphTrace P X Ω (M/a) := by
  classical
  have inc : StrictMono H := strictMono_of_deriv_pos fun t => pa.trans_le (low t)
  let G := (inc.orderIsoOfSurjective H (degree_one two_pi_pos dh.continuous deg)).toHomeomorph
  let f := I ∘ G.symm
  have val (t) : f (H t) = I t := congrArg I (G.symm_apply_apply t)
  let Q : Plane → Plane := fun q => if q.2 = f q.1 then T q else q
  have on_graph (t) : Q (H t,I t) = T (H t,I t) := ite_eq_left (val t).symm
  have meet : MeetsGraphs 1 5 Q := by
    intro g _ _ _
    by_cases e : g = f
    · subst g
      obtain ⟨t,u,tu⟩ := hit
      exact ⟨H t,by rw [val,on_graph,tu]; exact (val u).symm⟩
    · obtain ⟨x,hx⟩ := Function.ne_iff.mp e
      exact ⟨x,by simp [Q,hx]⟩
  let A := fun z : Angles => embedPoint (Q (z.1.re,z.2.re))
  have agreeQ (q : Plane) (_ : q.2 ∈ Icc 1 5) : A (embedPoint q) = embedPoint (Q q) := rfl
  obtain ⟨U,L,J,m,c,d,p,b,l,eq⟩ := graph_trace (P := A) meet Ω H I dh di deg per hi pa pm
    low up real agreeQ
  refine ⟨U,L,J,m,c,d,p,b,l,fun t => ?_⟩
  have same : P (X t) = A (X t) := by
    rw [real t,agree,← on_graph]
    rfl
  rw [← eq t,RotationSeries.residual,RotationSeries.residual,same]

end PlasmaLean.Circular.Construction.Flow.Persist
