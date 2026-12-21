/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistReal

/-! # Slope bounds on the real trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

theorem trace_bounds {X : ℂ → Angles} {H I : ℝ → ℝ} {δ N : ℝ}
    (an : ∀ t : ℝ, AnalyticAt ℂ X t) (per : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles))
    (close : CloseGraph X H I δ) (lo : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (high : ∀ t, |deriv I t| ≤ N) (md : δ ≤ 1/8) :
    (∀ t, 1/8 ≤ deriv (fun u => (traceReal X u).1) t) ∧
      ∀ t, |deriv (fun u => (traceReal X u).2) t| ≤ N+1 := by
  have diff := (trace_regular (fun t => (an t).differentiableAt) an per).1.differentiable
    (by norm_num)
  have bd (t : ℝ) := (trace_close an per close t).2
  constructor
  · intro t
    have d : HasDerivAt (fun u => (traceReal X u).1) (deriv (traceReal X) t).1 t :=
      (diff t).hasDerivAt.fst
    rw [d.deriv]
    have b := bd t
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq] at b
    linarith [(abs_le.mp b.1).1,(lo t).1]
  · intro t
    have d : HasDerivAt (fun u => (traceReal X u).2) (deriv (traceReal X) t).2 t :=
      (diff t).hasDerivAt.snd
    rw [d.deriv]
    have b := bd t
    simp only [Prod.dist_eq,max_le_iff,Real.dist_eq] at b
    linarith [abs_sub_abs_le_abs_sub (deriv (traceReal X) t).2 (deriv I t),b.2,high t]

end PlasmaLean.Circular.Construction.Flow.Persist
