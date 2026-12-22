/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealTransform

/-! # Uniform central real bounds before the pressure scale is chosen -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy


open scoped RealInnerProductSpace
variable {K B : Map3} {g : Label} {t x r β : ℝ}


theorem real_speed (a : WindingTrace K B t x r β)
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ag : AnalyticOnNhd ℝ g univ)
    (h : MarkedSeed (K ∘ relabel g) (a.X ∘ relabel g) x β) (q : Plane) :
    r ≤ (CoilControl.Newton.components (induced (K ∘ relabel g) (a.X ∘ relabel g)) h.F q).2 := by
  obtain ⟨s,ps,e⟩ := h.vel q
  rw [(induced_velocity (h.imm q) e (h.pot q) ps).2]
  obtain ⟨v,w,pw,vel,_⟩ := a.flow (relabel g q)
  have d : HasFDerivAt (relabel g)
      ((fderiv ℝ g q).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (ag q trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [fderiv_comp q (ak _ trivial).differentiableAt d.differentiableAt,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ← vel, ← map_smul] at e
  have eq := congrArg Prod.snd (imm _ e)
  rw [d.fderiv] at eq
  change 1 = s*w at eq
  change r ≤ 1/s
  rw [le_div_iff₀ ps,eq,mul_comm]
  exact mul_le_mul_of_nonneg_left pw ps.le

private theorem real_reference {ω : ℝ} (base : ImmersedSeed K B ω) :
    ∃ C D E A : ℝ, 0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < A ∧ ∀ p,
      (induced K B).c p ≤ C ∧ (induced K B).det p ∈ Icc D A ∧ (induced K B).e p ≤ E := by
  have ab : AnalyticOnNhd ℝ B univ := base.gradient ▸ gradient_analytic base.ak base.af base.imm
  have per := induced_periodic (B := B) base.kx base.ku
    (by rw [← base.gradient]; exact (surfaceGrad_periodic base.kx base.ku base.fx base.fu).1)
    (by rw [← base.gradient]; exact (surfaceGrad_periodic base.kx base.ku base.fx base.fu).2)
  let u := induced K B
  have reg := u.regular_of_periodic (induced_analytic base.ak ab base.imm)
    per.1 per.2 (induced_pos base.imm).1 (induced_pos base.imm).2 base.pos
  let T := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have cp : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have ne : T.Nonempty := ⟨(0,0),⟨le_rfl,two_pi_pos.le⟩,⟨le_rfl,two_pi_pos.le⟩⟩
  have cd : Continuous u.det := (reg.ca.mul reg.cc).sub (reg.cb.pow 2)
  obtain ⟨p,_,c⟩ := cp.exists_isMaxOn ne reg.cc.continuousOn
  obtain ⟨q,_,d⟩ := cp.exists_isMinOn ne cd.continuousOn
  obtain ⟨y,_,e⟩ := cp.exists_isMaxOn ne reg.ce.continuousOn
  obtain ⟨z,_,m⟩ := cp.exists_isMaxOn ne cd.continuousOn
  refine ⟨_,_,_,_,reg.pos p,reg.pd q,reg.pe y,reg.pd z,?_⟩
  intro w
  obtain ⟨a,ha,hc,hd,he⟩ := reg.per w
  change u.c w ≤ _ ∧ u.det w ∈ _ ∧ u.e w ≤ _
  rw [hc,hd,he]
  exact ⟨c ha,⟨d ha,m ha⟩,e ha⟩


theorem real_central {ω r₀ : ℝ} (base : ImmersedSeed K B ω) (pr : 0 < r₀) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {t x r β : ℝ} (a : WindingTrace K B t x r β)
      {g : Label}, AnalyticOnNhd ℝ g univ → (∀ q : Plane, a.A (g q,q.2) = q.1) →
      t ≤ 1 → r₀ ≤ r → ∀ h : MarkedSeed (K ∘ relabel g) (a.X ∘ relabel g) x β,
      (induced (K ∘ relabel g) (a.X ∘ relabel g)).RealBounds h.F δ M := by
  obtain ⟨C,D,E,A,pc,pd,pe,pa,bd⟩ := real_reference base
  let δ := min (D/4) r₀
  have pδ : 0 < δ := by unfold δ; positivity
  let P := √(C*(E+2)/δ)
  have pp : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨δ,C+4*A+(E+2)+P,pδ,by positivity,?_⟩
  intro t x r β a g ag right small le h
  let v := induced (K ∘ relabel g) (a.X ∘ relabel g)
  have margin (q) : δ^2 ≤ v.disc 0 q (fderiv ℝ h.F q (1,0)) := by
    rw [marked_discriminant h]
    exact pow_le_pow_left₀ pδ.le (((min_le_right _ _).trans le).trans
      (real_speed a base.ak base.imm ag h q)) 2
  have bounds (q) : v.c q ≤ C ∧ v.e q ≤ E+2 ∧ v.det q ∈ Icc δ (4*A) := by
    obtain ⟨⟨l,u⟩,c,d,e,_⟩ := real_transform a base.ak ag right h q
    obtain ⟨hc,⟨ld,ud⟩,he⟩ := bd (relabel g q)
    refine ⟨c.trans_le hc,e.trans_le (by linarith),?_⟩
    rw [d]
    have low : (1/4:ℝ) ≤ (fderiv ℝ g q (1,0))^2 := by nlinarith
    have up : (fderiv ℝ g q (1,0))^2 ≤ 4 := by nlinarith
    have pos : 0 < (fderiv ℝ g q (1,0))^2 := by linarith
    rw [mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    exact ⟨(mul_le_mul_of_nonneg_left up pδ.le).trans (by
      linarith [show δ ≤ D/4 from min_le_left _ _]), by nlinarith⟩
  apply MetricData.RealBounds.of_marked h _ _ _ _ margin
  · exact fun q => (bounds q).1.trans (by linarith)
  · exact fun q => (bounds q).2.1.trans (by linarith)
  · exact fun q => ⟨(bounds q).2.2.1,(bounds q).2.2.2.trans (by linarith)⟩
  intro q
  obtain ⟨c,e,det⟩ := bounds q
  apply le_trans (b := P) _ (by linarith)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ pδ,mul_comm]
  have m := margin q
  simp only [MetricData.disc,MetricData.level,mul_zero,add_zero] at m
  have pos : 0 ≤ v.e q := real_inner_self_nonneg
  exact ((mul_le_mul_of_nonneg_right det.1 (sq_nonneg _)).trans
    (by linarith [sq_nonneg δ] : v.det q * _ ≤ v.c q * v.e q)).trans
      (mul_le_mul c e pos pc.le)

end Persist
end PlasmaLean.Circular.Construction.Flow
