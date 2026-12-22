/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRecover
public import PlasmaLean.Design.CircularMovingReturn

/-! # Recovering the central zero from the two original jumps -/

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

def ReturnGeometry (R z : ℝ → ℝ → ℝ) (V : Set Space) (G : Space → Space)
    (η t a b β s : ℝ) (g : Label) :=
  ∃ (γ δ D C r N m M σ : ℝ) (S : ℝ → MetricSheet t m M β),
    0 < γ ∧ 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1 ∧
    0 < δ ∧ (S a).r ≤ s ∧
    (S a).g = induced (torusMap R z ∘ relabel g) (G ∘ (torusMap R z ∘ relabel g)) ∧ 0 < D ∧ C*D < r ∧ 2*δ+|a-b| ≤ D ∧
    0 < m ∧ 0 < M ∧
    (∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).StrongPair (S x) D C r N f x y) ∧ σ ≠ 0 ∧
    ∀ᶠ x in 𝓝 a, x ∈ threeWindow γ δ a → 0 < σ*(x-a) →
      OuterRealization (S x) R z V G x

theorem ReturnGeometry.prepare {R z : ℝ → ℝ → ℝ} {V : Set Space} {G : Space → Space}
    {η t u a b β r s : ℝ} {g : Label} {B : Map3}
    (d : ReturnGeometry R z V G η (t-u) a b β s g)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (emb : EmbeddedTorus R z)
    (v : WindingTrace (torusMap R z) B u a r β) (w : WindingTrace (torusMap R z) B t b s 0)
    (val : ∀ q, G (torusMap R z q) = v.X q)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, v.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (v.A q,q.2) = q.1) : ReturnData R z V G η (t-u) a b β := by
  obtain ⟨γ,δ,D,C,r',N,m,M,σ,S,pg,bd,pd,le,eq,p,sm,wd,hm,hM,data,side,phys⟩ := d
  refine ⟨γ,δ,D,C,r',N,m,M,σ,S,pg,bd,pd,?_,p,sm,wd,hm,hM,data,side,phys⟩
  have ratio : 1 ≤ threeRatio D C r' N (1/2) 2 m M := by
    let l := min (r'-C*D) (1/(M*2^2))
    let h := max l (max (N+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*h/l
    have pl : 0 < l := lt_min (sub_pos.mpr sm) (by positivity)
    have ub : l ≤ h := le_max_left _ _
    rw [le_div_iff₀ pl]
    linarith
  have small : 8192*γ ≤ min η 1 := by nlinarith
  obtain ⟨ma,x,mx,ax⟩ := window_neighbor hp ha pg small pd
  have mb := (window_neighbor hp hb pg small pd).1
  have c := (data b mb x mx a ma ax).prepared.surface
  have dist : |a-b| ≤ D := by linarith
  have step : x-a ≤ D := by
    have l : |x-a| ≤ δ := mx.2
    linarith [le_abs_self (x-a),abs_nonneg (a-b)]
  have first := (c.realize hm hM step dist).1
  have iden : G ∘ (torusMap R z ∘ relabel g) = v.X ∘ relabel g := funext fun q => val _
  rw [iden] at eq
  have total : WindingTrace (torusMap R z) B (t-u+u) b s 0 := by rwa [sub_add_cancel]
  exact (S a).central_relabel v total ak ag right left eq emb.immersion le hm hM first

end PlasmaLean.Circular.Construction.Flow
