/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistGraphHit
public import PlasmaLean.Design.CircularPersistTraceBounds
public import PlasmaLean.Design.CircularPersistStayReal
public import PlasmaLean.Design.CircularPersistTrace

/-! # Graph traces for all sufficiently close analytic trials -/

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

def IntersectionData (T : Plane → Plane) (H I : ℝ → ℝ) :=
  ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ (P : Angles → Angles) (X : ℂ → Angles),
    (∀ q, P (embedPoint q) = embedPoint (T q)) →
    (∀ t : ℝ, AnalyticAt ℂ X t) → (∀ t : ℝ, RealPair (X t)) →
    (∀ z, X (z+2*π) = X z + ((2*π,0):Angles)) →
    CloseGraph X H I δ → ∀ Ω, GraphTrace P X Ω L

theorem intersection_data {T : Plane → Plane} {f H I : ℝ → ℝ} {r Ω : ℝ} {ρ : Plane → ℝ}
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π)) (pr : 0 < r)
    (atT : AnalyticOnNhd ℝ T (band f r)) (dt : degree T) (ar : Preserves (band f r) T ρ)
    (ins : ∀ q ∈ band f r, q.2 ∈ Icc 1 5)
    (ah : AnalyticOnNhd ℝ H univ) (dh : ∀ t, H (t+2*π) = H t + 2*π)
    (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3) (sur : Function.Surjective H)
    (eq : ∀ t, I t = f (H t)) (rot : ∀ t, T (H t,I t) = (H (t+Ω),I (t+Ω))) :
    IntersectionData T H I := by
  let Y := fun t => (H t,I t)
  have ai : AnalyticOnNhd ℝ I univ := by
    rw [show I = f ∘ H from funext eq]
    exact fun t _ => (af _ trivial).comp (ah t trivial)
  have ay : AnalyticOnNhd ℝ Y univ := fun t _ => (ah t trivial).prod (ai t trivial)
  have pi : Function.Periodic I (2*π) := fun t => by rw [eq,dh,pf,eq]
  have dy (t) : Y (t+2*π) = Y t + ((2*π,0):Plane) := by simp [Y,dh,pi t]
  have der (t) : deriv Y t = (deriv H t,deriv I t) :=
    ((ah t trivial).differentiableAt.hasDerivAt.prodMk
      (ai t trivial).differentiableAt.hasDerivAt).deriv
  have inv (t) : (T (t,f t)).2 = f (T (t,f t)).1 := by
    obtain ⟨u,rfl⟩ := sur t
    rw [← eq u,rot]
    exact eq _
  obtain ⟨s,δ,ps,le,pδ,hit⟩ := graph_hit (Y := Y) af pf pr atT dt ar inv ay.contDiff dy
    (fun t => by simp [Y,band,eq,pr]) (fun t => by rw [der]; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (low t).1) rot
  obtain ⟨d,pd,stay⟩ := stay_real (H := H) (I := I) (band_open af.continuous s)
    (fun y => by simp [band,pf y.1]) ay.continuous dy (fun t => by simp [band,eq,ps])
  obtain ⟨N,high⟩ := height_bound ai pi
  have pn := (abs_nonneg _).trans (high 0)
  refine ⟨min δ (min d (1/8)),(N+1)/(1/8),by positivity,by positivity,?_⟩
  intro P X agree an re per close
  obtain ⟨cz,dz,_⟩ := trace_regular (fun t => (an t).differentiableAt) an per
  have near := trace_close an per close
  obtain ⟨lo,up⟩ := trace_bounds an per close low high (min_le_of_right_le (min_le_right _ _))
  have mz (t) := stay t _ ((near t).1.trans (min_le_of_right_le (min_le_left _ _)))
  have meet := hit _ cz dz mz (fun t => lt_of_lt_of_le (by norm_num) (lo t)) (fun t => by
    rw [der]
    exact ⟨(near t).1.trans (min_le_left _ _),(near t).2.trans (min_le_left _ _)⟩)
  have diff := cz.differentiable (by decide)
  refine hit_trace (H := fun t => (traceReal X t).1) (I := fun t => (traceReal X t).2)
    diff.fst diff.snd (fun t => congrArg Prod.fst (dz t))
    (fun t => by simpa using congrArg Prod.snd (dz t)) ?_ (by norm_num) (by positivity)
    lo up (fun t => (re t).embed) agree meet
  intro t
  exact ins _ (lt_of_lt_of_le (mz t : |(traceReal X t).2 - f (traceReal X t).1| < s) le)

end Persist

end PlasmaLean.Circular.Construction.Flow
