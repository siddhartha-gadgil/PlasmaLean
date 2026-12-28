/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakOpen

/-! # Uniform half-jump prices for arbitrarily strong positive-thickness coils -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift TraceProduct
open scoped RealInnerProductSpace ContDiff


variable {μ p q τ : ℝ} {C : CurvedFace → CurvedFace → ℝ → Prop} {req : CoilRequirement}

theorem trace_current (h : ByTracing μ p q C req) (U₀ : ℝ) :
    ByTracing μ p q (fun i o l => C i o l ∧ ReferenceJump U₀ i o l)
      (fun v H => req v H ∧ SmallSheet ((U₀+1)/2) v H) := by
  intro i o l U V D T pl ref sel cp inside
  obtain ⟨E,near,ok⟩ := h pl ref sel.1 cp inside
  let F := {x : TraceTuple |
    (∀ q, ‖l • evaluated x.2.1 q - l • evaluated x.2.2.1 q‖/2 ≤ (U₀+1)/2) ∧
      ∀ q, ‖l • evaluated x.2.2.2.1 q - l • evaluated x.2.2.2.2 q‖/2 ≤ (U₀+1)/2}
  refine ⟨E ∩ F,?_,?_⟩
  · intro A B G H a b g d
    apply inter_mem (near _ _ _ _ a b g d)
    have j := evaluated_price (l:=l) (U₀:=U₀) (A:=A) (B:=B)
      (fun q => by rw [a,b]; exact sel.2.1 _ (mem_range_self q))
    have k := evaluated_price (l:=l) (U₀:=U₀) (A:=G) (B:=H)
      (fun q => by rw [g,d]; exact sel.2.2 _ (mem_range_self q))
    let w : TraceTuple := (0,A,B,G,H)
    have c₁ : ContinuousAt (fun x : TraceTuple => (x.2.1,x.2.2.1)) w := by fun_prop
    have c₂ : ContinuousAt (fun x : TraceTuple => x.2.2.2) w := by fun_prop
    exact inter_mem (c₁.eventually j) (c₂.eventually k)
  intro j x y A B G H v I h fi fo a
  exact ⟨ok v I h.1 fi fo a,h.2⟩

theorem priced_coils (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pt : 0 < τ)
    (hc : ByNarrowing C) (hd : ByTracing μ p q C req) :
    ∃ (K : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ ∀ M : ℝ, WeakCoilFamily μ p q τ
      (fun {_} {l} {_} {_ _ _ _} v H =>
        (req v H ∧ SmallSheet U₀ v H) ∧ PolarShape K ρ v H ∧ M < l) := by
  obtain ⟨K,ρ,U₀,pρ,supply⟩ := measured_reference hc μ p q τ 1 hp pq qh pt one_pos
  refine ⟨K,ρ,(U₀+1)/2,pρ,?_⟩
  intro M
  obtain ⟨l,pl,large,i,o,U,V,D,r,ctrl,c,extra,jump,cov⟩ := supply M
  exact weak_from_stack
    (C:=fun i o l => (C i o l ∧ ReferenceJump U₀ i o l) ∧ ReferenceCover K ρ i o ∧ M < l)
    hp pq qh pl r ctrl extra ⟨⟨c,jump⟩,cov,large⟩
    (trace_polar (C:=fun i o l => C i o l ∧ ReferenceJump U₀ i o l)
      (req:=fun v H => req v H ∧ SmallSheet ((U₀+1)/2) v H) (trace_current hd U₀) K pρ M)

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
