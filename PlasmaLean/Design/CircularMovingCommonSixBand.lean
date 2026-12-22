/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCommonSixPair

/-! # Uniform constants for restarting the analytic rotation iteration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

open RotationSeries


def pinnedCost (M K w γ N : ℝ) := (8*(4+N)+1)*pairCost M K w γ N

theorem CommonSix.banded {T : Plane → Plane} {f : ℝ → ℝ} {H : ℝ ≃o ℝ}
    {Ω σ c r γ M K w N : ℝ}
    (prep : CommonSix T H (f ∘ H) Ω γ M K w) (high : ∀ t, |deriv (f ∘ H) t| ≤ N)
    (af : AnalyticOnNhd ℝ f univ) (pf : Function.Periodic f (2*π))
    (ah : AnalyticOnNhd ℝ (fun t => H t) univ) (dh : ∀ t, H (t+2*π) = H t+2*π)
    (low : ∀ t, deriv (fun u => H u) t ∈ Icc (1/4:ℝ) 3)
    (pc : 0 < c) (pr : 0 < r)
    (dt : ∀ q ∈ band f r, DifferentiableAt ℝ T q)
    (tw : ∀ q ∈ band f r, c < σ * deriv (fun u => (T (q.1,u)).1) q.2)
    :
    let b := w/3
    let D := pinnedCost M K w γ N
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      let U := {ω : ℝ | |ω-Ω| < δ ∧ ω/(2*π) ∈ CoilControl.retained γ 6}
      ∃ (Y : ℝ → ℂ → Angles) (s : ℝ → ℝ),
        (∀ ω ∈ U, StripLift T H (f ∘ H) ω ε b (Y ω) ∧ (traceReal (Y ω) (s ω)).1 = 0 ∧
          (∀ z : ℂ, |z.im| < b → ‖deriv (Y ω) z‖ ≤ 4+N) ∧
          ∀ t, traceReal (Y ω) t ∈ band f r) ∧
        ∀ ω ∈ U, ∀ ν ∈ U, ∀ z : ℂ, |z.im| < b →
          ‖Y ν (z+s ν) - Y ω (z+s ω)‖ ≤ D*|ν-ω| := by
  intro b B
  let D := pairCost M K w γ N
  let A := 4+N
  have pg := prep.2.2.1
  have pw := prep.2.2.2.1
  have pn := (abs_nonneg _).trans (high 0)
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < b := by unfold b; positivity
  have ai : AnalyticOnNhd ℝ (f ∘ H) univ := fun t _ => (af _ trivial).comp (ah t trivial)
  let X := fun t => (H t,f (H t))
  have cx : Continuous X := H.continuous.prodMk ai.continuous
  have dx (t) : X (t+2*π) = X t + ((2*π,0):Plane) := by simp [X,dh,pf (H t)]
  obtain ⟨ε,pe,stay⟩ := stay_real (H := H) (I := f ∘ H) (band_open af.continuous r)
    (fun y => by simp [band,pf y.1]) cx dx (fun t => by simp [band,pr])
  have get := prep.close ai (fun t => by simp [dh,pf (H t)]) low high pe
  have same {Y Z : ℂ → Angles} {ω : ℝ} (freq : ω/(2*π) ∈ CoilControl.retained γ 6)
      (y : StripLift T H (f ∘ H) ω ε b Y) (z : StripLift T H (f ∘ H) ω ε b Z) :
      ∃ v : ℝ, ∀ u : ℂ, |u.im| < b → Y u = Z (u+v) := by
    obtain ⟨v,eq⟩ := y.1.unique_shift z.1 (CoilControl.retained_irrational pg freq) pc dt tw
      (fun t => stay t _ ((y.1.2.2.2.2 t).1)) (fun t => stay t _ ((z.1.2.2.2.2 t).1))
    exact ⟨v,translate_unique y.2.1 z.2.1 y.2.2 z.2.2 eq⟩
  have ev : ∀ᶠ p : Plane in 𝓝 (Ω,Ω),
      p.1/(2*π) ∈ CoilControl.retained γ 6 → p.2/(2*π) ∈ CoilControl.retained γ 6 →
      let L := fun ω => StripLift T H (f ∘ H) ω ε b
      (∃ Y, L p.1 Y ∧ ∀ z : ℂ, |z.im| < b → ‖deriv Y z‖ ≤ A) ∧ (∃ Z, L p.2 Z) ∧
      ∀ Y Z, L p.1 Y → L p.2 Z → ∃ v : ℝ, ∀ z : ℂ, |z.im| < b →
        ‖Z (z+v)-Y z‖ ≤ D*|p.2-p.1| := by
    filter_upwards [get] with p pair
    intro f₁ f₂ L
    obtain ⟨A,B,ha,hb,sl,bd⟩ := pair f₁ f₂
    refine ⟨⟨A,ha,fun u hu => (sl u hu).1⟩,⟨B,hb⟩,?_⟩
    intro Y Z y z
    obtain ⟨s,hs⟩ := same f₁ y ha
    obtain ⟨t,ht⟩ := same f₂ hb z
    refine ⟨s+t,?_⟩
    intro u hu
    have mem : |(u+s).im| < b := by simpa using hu
    rw [hs u hu,Complex.ofReal_add,← add_assoc,← ht _ mem]
    exact bd _ mem
  obtain ⟨δ,pδ,near⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε,δ,pe,pδ,?_⟩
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
  refine ⟨Y,s,fun ω x => ⟨l ω x,hs ω x,sl ω x,fun t => stay t _ (((l ω x).1.2.2.2.2 t).1)⟩,?_⟩
  intro ω x ν y z hz
  obtain ⟨v,bd⟩ := (near (dist' x y) x.2 y.2).2.2 _ _ (l ω x) (l ν y)
  change _ ≤ ((8*A+1)*D)*_
  rw [mul_assoc]
  exact pin (l ν y) pb pa (sl ν y) (hs ω x) (hs ν y) bd z hz


end Persist
end PlasmaLean.Circular.Construction.Flow
