/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditReferenceData

/-! # The analytic reference fields in every neighbourhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit
open scoped Classical

/-- The reference theorem, with the order of choices explicit. The outer
interface can be chosen in every neighbourhood, for any positive shell
budget, with the same signed current and the same middle field. -/
theorem reference : ∃ (P : Poly) (S w : ℝ → ℝ → ℝ) (κ η₀ : ℝ),
    Basis P S w κ η₀ ∧ Launches P S w κ := by
  obtain ⟨P,ι,κ,η,R,z,S,w,a,b,δ,N,hh,fit,vac,ap,pe,pd,_,_,ref,_,cores,small,_,_,
    ⟨γ,pγ,mι⟩,ak,dioph,src,inner,get⟩ := labelled_jumps (1/2) (by norm_num) (by norm_num)
  have co := (cores 1 one_pos).outer
  have inside := (cores 1 one_pos).inner.inner.trans (cores 1 one_pos).strict.subset
  have axis : mirrorAxis ⊆ core S w :=
    fun _ hx => inside (show infDist _ mirrorAxis < a from (infDist_zero_of_mem hx).trans_lt ap)
  refine ⟨P,S,w,κ,2*η,?_,?_⟩
  · refine ⟨hh,fit,vac,ref,ak,small,⟨a,ap,inside⟩,
      Solid.centered ref.2.2.2.2.1 (ref.2.1 1 one_pos).R_pos co.compact axis,
      ?_,co.regular,by positivity,(fun j hj k => by simpa only [pow_one] using dioph j hj k),src⟩
    have thin : closure (core S w) ⊆ {y | infDist y mirrorAxis ≤ 1/2} :=
      closure_minimal (fun _ hy => (show infDist _ mirrorAxis < 1/2 from co.outer hy).le)
        (isClosed_le (continuous_infDist_pt _) continuous_const)
    exact fun _ hx => lt_of_le_of_lt (thin hx) (by norm_num)
  intro μ p q τ M hp pq qh pt
  obtain ⟨A,h,ω,r,_,_,pr,_,mω,_,cl,_,strict,dis,sub,inc,fields⟩ := inner
  obtain ⟨l,pl,big,u,t,_,_,_,_,x,_,y,_,_,_,_,_,β,bpos,cur,F,_,vf,_,first,_,s,i,_,ix,iy,_,_,
    oi,ri,pi,ji,labi,iper,_,nxt⟩ := get μ p q τ M hp pq qh pt
  have ei : core i.R i.z = core S w := by unfold core; rw [← ri]; rfl
  let I := l*(2*π*β)/μ
  have period : μ*I = l*(2*π*β) := mul_div_cancel₀ _ hp.ne'
  have sign : 0 < κ*I := by
    rw [show κ*I = l*(2*π)*(κ*β)/μ by unfold I; ring]
    exact div_pos (mul_pos (mul_pos pl two_pi_pos) bpos) hp
  refine ⟨l,I,i,thickening δ (range (torusMap S w)),big,?_,?_⟩
  · refine ⟨pl,ix,?_,ri,ei,?_,Solid.centered i.emb pi (by rw [ei]; exact co.compact)
      (by rwa [ei]),⟨isOpen_thickening,ri.subset.trans (self_subset_thickening pd _)⟩,
      ?_,?_,?_,of_face pi labi pl,cur,sign,?_,fun φ => (iper φ).trans period.symm,
      scaled_frame i pl,ji⟩
    · rw [ix]; exact StrengthAudit.given_reference fit pl
    · rwa [ei]
    · rw [ix]; exact vac.smul l
    · rw [iy]; exact vf.smul l
    · rw [ix]; exact of_polynomial ref ak pl
    · rwa [ix]
  intro W iw σ ps
  obtain ⟨_,ξ,v,_,_,_,irr,_,_,B,c,lab,emb,_,nest,_,tor,seed,per,thin,V,sv,stack,_,o,D,ox,_,
    labo,outerzero,ro,eo,jo,oo,po,op,out,vo,zero,_,ctrl,near⟩ :=
    (nxt σ ps (interior W) isOpen_interior iw).exists
  obtain ⟨_,_,_,dom,_,vv,_⟩ := stack
  have d : Stress.StackDomains i.R i.z o.R o.z domain V D := by
    refine ⟨i.emb,o.emb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ei]; exact dom.oi
    · rw [eo]; exact dom.oo
    · rw [ei]; exact dom.ci
    · rw [eo]; exact dom.co
    · rw [ei,eo]; exact dom.nested
    · rw [ei]; exact dom.first
    · rw [ei,eo]; exact dom.middle
    · change range i.toTestFace.map ⊆ _
      rw [ri]; exact dom.inside
    · change range o.toTestFace.map ⊆ _
      rw [ro] at out ⊢
      exact subset_inter (dom.outside.trans inter_subset_left) out
  refine ⟨o,V,D,?_,ctrl,near.trans interior_subset⟩
  refine ⟨?_,?_,sv,d.middle,?_,⟨op,out⟩,⟨B,c,ξ,ro,?_,?_,outerzero⟩,
    of_face po labo pl,scaled_frame o pl,jo⟩
  · refine ⟨pi,po,?_,oo,?_,?_,d,?_,?_,ox.trans iy.symm,vo,zero,ji,jo,torusMap B c,ξ,β,?_,irr,ro⟩
    · rw [ei]; exact oi
    · rw [ei,eo]; exact nest
    · rw [eo]; exact thin
    · rw [ix]; exact vac
    · rw [iy]; exact vf.mono vv.isOpen sv
    · rw [ox]; exact seed
  · refine ⟨?_,?_,?_,?_⟩
    · exact fun φ => by rw [iper]; exact cur
    · refine ⟨P,ix,hh,fit,small,a,ap,?_⟩
      rw [ei]
      exact (cores 1 one_pos).inner.inner.trans (cores 1 one_pos).strict.subset
    · exact ⟨torusMap B c,ro,fun φ => by rw [ox,per]; exact cur⟩
    · refine ⟨A,h,R,z,ω,ι,retained_irrational (by positivity) mω,retained_irrational pγ mι,
        cl,strict,dis,?_,?_,?_⟩
      · rw [ei]; exact sub
      · rw [ei]; exact inc
      · rw [ei,ix]; exact fields l pl
  · refine Solid.centered o.emb po d.co ?_
    rw [eo]
    exact axis.trans (subset_closure.trans nest)
  · rw [iy]; exact of_seed seed.some emb tor.R_pos irr lab pl
  · intro φ
    rw [iy,per,period]
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
