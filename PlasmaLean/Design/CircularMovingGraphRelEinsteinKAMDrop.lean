/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMRate

/-! # The analytic comparison bounds the dimensionless pressure jump -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace KAMCost

open PlasmaLean.Circular.CoilControl.Newton

variable {t m M β D C r R ξ x y : ℝ} {S T : MetricSheet t m M β}

theorem prepared_limit (h : S.PreparedPair T D C r R ξ x y) :
    1.056e18 * D ≤ 1 ∧ 1.1e36 * |t| ≤ 1 := by
  obtain ⟨q,A,B,J,Q,d,w,_,_,_,_,v,_,tube,_⟩ := h
  have b := (norm_nonneg _).trans (d.speed 0 (center d.pair.setup).2.1).1
  have j := launch_cap (rate_floor tube w)
  have u : 1.056e18 * D ≤ 1 := by
    linarith only [v,j,mul_nonneg b (sq_nonneg D)]
  have p := d.pd
  have l := pow_le_pow_left₀ (by positivity) u 2
  exact ⟨u,by linarith only [l,d.drop,sq_nonneg D]⟩

theorem strong_limit (h : S.StrongPair T D C r R ξ x y) :
    1.056e18 * D ≤ 1 ∧ 1.1e36 * |t| ≤ 1 := by
  obtain ⟨q,A,B,J,Q,d,w,p,l,u,e,v,c,_,_,rest⟩ := h
  exact prepared_limit (S:=S) (T:=T) (ξ:=ξ) (C:=C) (r:=r) (R:=R)
    (x:=x) (y:=y) ⟨q,A,B,J,Q,d,w,p,l,u,e,v,c,rest⟩

variable {a b γ η δ N : ℝ}

theorem neighbor (pg : 0 < γ) (pd : 0 < δ) (hM : 0 < M)
    (s : C*D < r) (p : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (bound : 8192 * threeRatio D C r N (1/2) 2 m M * γ ≤ min η 1) :
    b ∈ threeWindow γ δ b ∧ a ∈ threeWindow γ δ a ∧ ∃ x ∈ threeWindow γ δ a, a < x := by
  have ratio : 1 ≤ threeRatio D C r N (1/2) 2 m M := by
    let l := min (r-C*D) (1/(M*2^2))
    let h := max l (max (N+C*D) (1/(m*(1/2)^2)))
    change 1 ≤ 2*h/l
    have pl : 0 < l := lt_min (sub_pos.mpr s) (by positivity)
    have ub : l ≤ h := le_max_left _ _
    rw [le_div_iff₀ pl]
    linarith
  have small : 8192*γ ≤ min η 1 := by nlinarith only [pg,bound,ratio]
  exact ⟨(window_neighbor p hb pg small pd).1,window_neighbor p ha pg small pd⟩

variable {u : ℝ} {G : Space → Space} {Ω : Set Space} {U V : ℝ → ℝ → ℝ}

/-- This is a limitation of the analytic return certificate in the
construction, independent of the current estimate. -/
theorem return_limit (h : ReturnData U V Ω G η t a b β)
    (p : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3) :
    1.1e36 * |t| ≤ 1 := by
  obtain ⟨γ,δ,D,C,r,N,m,M,σ,S,pg,bd,pd,_,_,sm,_,_,hM,data,_⟩ := h
  obtain ⟨mb,ma,x,mx,ax⟩ := neighbor pg pd hM sm p ha hb bd
  exact (strong_limit (data b mb x mx a ma ax)).2

theorem quadratic_limit {g : Label}
    (h : QuadraticGeometry U V Ω G η t a b β u g)
    (p : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3) :
    1.1e36 * |t| ≤ 1 := by
  obtain ⟨γ,δ,D,C,r,N,m,M,σ,S,_,pg,bd,pd,_,_,_,sm,_,_,hM,data,_⟩ := h
  obtain ⟨mb,ma,x,mx,ax⟩ := neighbor pg pd hM sm p ha hb bd
  exact (prepared_limit (data b mb x mx a ma ax).prepared).2


end KAMCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
