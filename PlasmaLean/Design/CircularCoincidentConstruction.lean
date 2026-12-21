/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoincidentScale
public import PlasmaLean.Design.CircularCoincidentJump

/-! # Opposite sheet currents at separated windings on the same torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress

theorem coincident_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K : ℝ, 0 < K ∧ ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ r d β : ℝ, 0 < r ∧ 0 < d ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              Coincident p S w L μ P Q H (u^3) t x y r d β := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',_,
    r,c,C,pr,_,_,branch⟩ := current_construction ε he small
  obtain ⟨d,K,pd,pk,T,lim,total⟩ := o.controlled_zero as' in2
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',K,pk,?_⟩
  intro μ P Q H τ M pm pq qh pt
  let k := (P-H)/(P-Q)
  have big : 1 < k := (one_lt_div (sub_pos.mpr pq)).mpr (by linarith)
  have sq : Tendsto (fun v : ℝ => v^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using pow_pos (show 0 < v from hv) _
  obtain ⟨v,pv,⟨pick,tiny,L,pl,ml,e,f,smallL⟩,ht⟩ := sixth_selection lim
    (zero_lt_one.trans big) ((sq.eventually branch).and
      (joint_scale (K := K) (C := C) (S := H) pm pq pt M))
  obtain ⟨x,mx,ix,lo,hi,sg,β,bg,_,bh,A,⟨δ,pδ,V,vv,_,val,_⟩,period⟩ := pick
  have nz : β ≠ 0 := right_ne_zero_of_mul (ne_of_gt bg)
  obtain ⟨y,my,iy,drift,D⟩ := total _ ht
  have close := drift.trans tiny
  have lower : (v^2)^2/2 < |x-y| := by linarith [abs_sub_le x y κ]
  have upper : |x-y| < 3*(v^2)^2 := by
    rw [abs_sub_comm y κ] at close
    linarith [abs_sub_le x κ y,sq_nonneg (v^2)]
  have mid := (cores L pl).outer
  refine ⟨L,pl,ml,v^2,k*(v^2)^3,by positivity,lt_mul_of_one_lt_left (by positivity) big,
    e,f,x,mx,y,my,ix,iy,lo,hi,sg,drift,lower,upper,r,d,β,pr,pd,bg,smallL β nz bh,
    coincident ?_ (realize hh o mid as' D pm f) e f (by positivity)⟩
  refine ⟨A,δ,V,pδ,val,winding_balance hh o mid A pδ vv val pm e,seed_period o hh L,?_⟩
  intro z
  simp only [Pi.smul_apply,val]
  exact period L z

end PlasmaLean.Circular.Construction.Flow
