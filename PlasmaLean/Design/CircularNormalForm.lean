/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMagneticTwist
public import Mathlib.Analysis.Asymptotics.Ring

/-! # Cubic expansion in the new section coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p (2*π)} {Q H D : Plane → Plane} {A B τ : ℝ}

/-- Tangent to the ellipse in its clockwise parametrization. -/
def tangentMap (A B : ℝ) (z : Plane) : Plane := (A/B*z.2,-(B/A)*z.1)

private theorem tangent_eq (a : A ≠ 0) (b : B ≠ 0) (x y : Plane)
    (u : ellipseDot A B x x = 2) (d : ellipseDot A B x y = 0)
    (h : x.2*y.1 - x.1*y.2 = 2*τ) :
    y = τ • tangentMap A B x := by
  unfold ellipseDot at u d
  ext <;> simp only [tangentMap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · have eq : (2:ℝ)*y.1 = x.1*0 + A/B*x.2*(2*τ) := by
      rw [← h,← d,← u]
      field_simp
      ring
    linarith
  · have eq : (2:ℝ)*y.2 = x.2*0 - B/A*x.1*(2*τ) := by
      rw [← h,← d,← u]
      field_simp
      ring
    linarith

theorem twist_vector (hA : 0 < A) (hB : 0 < B) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) (c : CubicMap D)
    (val : ∀ α : ℝ, let z := ellipse A B α
      ellipseDot A B (monodromy z) (D z) = 0 ∧ pairing z.1 z.2 (D z) = 2*τ)
    (z : Plane) :
    D z = (τ * energy A B z) • tangentMap A B (monodromy z) := by
  obtain ⟨r,α,rfl⟩ := ellipse_surj hA.ne' hB.ne' z
  have u := ellipse_unit A B ha hb hd α
  have t := tangent_eq hA.ne' hB.ne' _ _ u (val α).1 (val α).2
  rw [ellipse_invariant A B ha hb] at u
  have en : energy A B (r • ellipse A B α) = r^2 := by
    unfold energy
    unfold ellipseDot at u ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (r^2/2)*u
  rw [c.scale,t,en,monodromy_smul]
  ext <;> simp only [tangentMap,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem chart_error (n : g.Normalizes Q H D) (ch : CubicMap H) (cd : CubicMap D)
    (hh : IsHarmonic p) (hp : Seed.Fits p) :
    (fun z => chart Q H (g.returnMap z) - monodromy (chart Q H z) - D (chart Q H z))
      =o[𝓝 (0:Plane)] (fun z => ‖z‖^3) := by
  obtain ⟨W,V,w,v,est⟩ := g.uniform_cubic hh hp
  have ex : g.Expansion W V := ⟨w,v,est⟩
  rw [Asymptotics.isLittleO_iff]
  intro δ hd
  let R := fun z => chart Q H (g.returnMap z) - monodromy (chart Q H z) - D (chart Q H z)
  have h : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ Metric.sphere (0:Plane) 1,
      ‖(e^3)⁻¹ • R (e • z)‖ < δ := by
    apply uniform_on (isCompact_sphere _ _) (fun e z => ‖(e^3)⁻¹ • R (e • z)‖ < δ)
    intro z _
    let l := 𝓝[≠] (0:ℝ) ×ˢ 𝓝 z
    have he : Tendsto Prod.fst l (𝓝[≠] 0) := tendsto_fst
    have hz : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
    have hi := he.mono_right nhdsWithin_le_nhds
    have tx : Tendsto (fun x : ℝ × Plane => x.1⁻¹ • chart Q H (x.1 • x.2)) l (𝓝 z) := by
      have a := (hz.add (hi.smul (((quadratic_cont n.1).tendsto _).comp hz))).add
        ((hi.pow 2).smul ((ch.cont.tendsto _).comp hz))
      simp only [zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at a
      apply a.congr'
      filter_upwards [he.eventually self_mem_nhdsWithin] with x hx
      change x.1 ≠ 0 at hx
      simp only [Function.comp_apply,chart,quadratic_smul n.1,ch.scale,smul_add,
        smul_smul,inv_mul_cancel₀ hx,one_smul]
      rw [show x.1⁻¹*x.1^2 = x.1 by field_simp,show x.1⁻¹*x.1^3 = x.1^2 by field_simp]
    have t := ((n.joint ex he hz).sub ((cd.cont.tendsto _).comp tx)).norm
    rw [sub_self,norm_zero] at t
    filter_upwards [t.eventually (gt_mem_nhds hd)] with x hx
    simp only [Function.comp_apply,cd.scale,inv_pow,← smul_sub] at hx
    exact hx
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Metric.ball_mem_nhds (0:Plane) hr] with z hz
  by_cases h0 : z = 0
  · have e : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
    have d0 : D 0 = 0 := by simpa using cd.scale 0 0
    have m0 : monodromy 0 = 0 := by simpa using monodromy_smul 0 0
    simp [h0,e,chart_zero n.1 ch,m0,d0]
  have zn := norm_ne_zero_iff.mpr h0
  have b := good (y := ‖z‖) (by simpa [Real.dist_eq] using hz) zn (‖z‖⁻¹ • z)
    (by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm h0)
  rw [smul_inv_smul₀ zn,norm_smul,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero 3 zn)),mul_comm] at b
  exact b.le

/-- In the new coordinates the first nonlinear term is tangent to the
ellipse with coefficient τ. The remainder is little-o in the full plane. -/
theorem MagneticTwist.normal_form (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      (∀ n : ℕ, ContDiff ℝ n (e : Plane → Plane)) ∧
      HasStrictFDerivAt (e : Plane → Plane) (ContinuousLinearMap.id ℝ Plane) 0 ∧
      AnalyticAt ℝ (e : Plane → Plane) 0 ∧
      (fun x => e (g.returnMap (e.symm x)) - monodromy x -
        (τ * energy A B x) • tangentMap A B (monodromy x)) =o[𝓝 (0:Plane)] (fun x => ‖x‖^3) := by
  obtain ⟨Q,H,D,n,ch,cd,_,_,val,e,he,src,tgt⟩ := h
  have h0 : e 0 = 0 := by rw [he,chart_zero n.1 ch]
  have hs := chart_strict n.1 ch
  rw [← he] at hs
  have ae : AnalyticAt ℝ (e : Plane → Plane) 0 := by
    rw [he]
    exact (chart_smooth n.1 ch ⊤).contDiffAt.analyticAt
  refine ⟨e,src,h0,fun k => by rw [he]; exact chart_smooth n.1 ch _,hs,ae,?_⟩
  have i := hs.to_local_left_inverse (g := (e.symm : Plane → Plane))
    (by filter_upwards [e.open_source.mem_nhds src] with z hz; exact e.left_inv hz)
  rw [h0] at i
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have it : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [iz] using i.continuousAt.tendsto
  have bo : (fun x => e.symm x) =O[𝓝 (0:Plane)] (fun x => x) := by
    simpa only [iz,sub_zero] using i.hasFDerivAt.isBigO_sub
  have big : (fun x => ‖e.symm x‖^3) =O[𝓝 (0:Plane)] (fun x => ‖x‖^3) :=
    bo.norm_left.norm_right.pow 3
  have a := ((chart_error n ch cd hh hp).comp_tendsto it).trans_isBigO big
  apply a.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [e.open_target.mem_nhds tgt] with x hx
  simp only [Function.comp_apply,← he,e.right_inv hx,twist_vector hA hB ha hb hd cd val]

end PlasmaLean.Circular.Construction.Flow
