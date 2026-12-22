/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPeriods
public import PlasmaLean.Design.CircularMovingCentral

/-! # A total winding trace in the straight coordinates of the intermediate trace -/

@[expose] public section
noncomputable section

open Set Real
open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

namespace PlasmaLean.Circular.CoilControl.Newton.WindingTrace
variable {K B : Map3} {t u x y r s β γ : ℝ}
    (a : WindingTrace K B t x r β) (b : WindingTrace K B u y s γ)
    {R : (ℝ × ℝ) → (ℝ × ℝ)}

theorem pull_dual (dk : Differentiable ℝ K) (dr : Differentiable ℝ R) (z v : (ℝ × ℝ)) :
    ⟪(b.X ∘ R) z, fderiv ℝ (K ∘ R) z v⟫ = fderiv ℝ (b.F ∘ R) z v := by
  rw [fderiv_comp z (dk _) (dr z),fderiv_comp z (b.af _ trivial).differentiableAt (dr z)]
  exact b.dual _ _

theorem pull_flow (dk : Differentiable ℝ K) (dr : Differentiable ℝ R)
    (sur : ∀ z, Function.Surjective (fderiv ℝ R z)) (z : (ℝ × ℝ)) :
    ∃ v : (ℝ × ℝ), s ≤ (fderiv ℝ R z v).2 ∧ fderiv ℝ (K ∘ R) z v = b.X (R z) ∧
      fderiv ℝ (b.A ∘ R) z v = y*(fderiv ℝ R z v).2 := by
  obtain ⟨v,w,pw,vel,lab⟩ := b.flow (R z)
  obtain ⟨d,e⟩ := sur z (v,w)
  rw [fderiv_comp z (dk _) (dr z),fderiv_comp z (b.aa _ trivial).differentiableAt (dr z)]
  refine ⟨d,?_⟩
  simp only [ContinuousLinearMap.comp_apply,e]
  exact ⟨pw,vel,lab⟩

def relabel (dk : Differentiable ℝ K) (ar : AnalyticOnNhd ℝ R univ)
    (sur : ∀ z, Function.Surjective (fderiv ℝ R z))
    (clock : ∀ z v, (fderiv ℝ R z v).2 = v.2)
    (px : ∀ x u, R (x+2*π,u) = R (x,u) + ((2*π,0) : (ℝ × ℝ)))
    (pu : ∀ x u, R (x,u+2*π) = R (x,u) + ((0,2*π) : (ℝ × ℝ)))
    (jac : ∀ z, fderiv ℝ (b.A ∘ R) z (1,0) ∈ Icc (1/4) 4) :
    WideTrace (K ∘ R) (a.X ∘ R) (u-t) y s γ where
  F := b.F ∘ R
  A := b.A ∘ R
  X := b.X ∘ R
  c := b.c
  af := fun z _ => (b.af _ trivial).comp (ar z trivial)
  aa := fun z _ => (b.aa _ trivial).comp (ar z trivial)
  ax := fun z _ => (b.ax _ trivial).comp (ar z trivial)
  fx := by
    intro x u
    simp only [Function.comp_apply,px]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.fx]
  fu := by
    intro x u
    simp only [Function.comp_apply,pu]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.fu]
  px := by
    intro x u
    simp only [Function.comp_apply,px]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.px]
  pu := by
    intro x u
    simp only [Function.comp_apply,pu]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.pu]
  jac := jac
  xa := by
    intro x u
    simp only [Function.comp_apply,px]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.xa]
  xu := by
    intro x u
    simp only [Function.comp_apply,pu]
    cases R (x,u)
    simp [Prod.mk_add_mk,b.xu]
  dual := b.pull_dual dk (fun z => (ar z trivial).differentiableAt)
  jump := by
    intro z
    simp only [Function.comp_apply,a.jump,b.jump]
    ring
  flow := by
    intro z
    obtain ⟨⟨v,w⟩,low,vel,lab⟩ := b.pull_flow dk (fun q => (ar q trivial).differentiableAt) sur z
    rw [clock] at low lab
    exact ⟨v,w,low,vel,lab⟩

end PlasmaLean.Circular.CoilControl.Newton.WindingTrace

namespace PlasmaLean.Circular.Construction.Flow.Persist
open PlasmaLean.Circular.CoilControl.Newton

variable {K B : Map3} {t u x y r s β γ : ℝ}
    (a : WindingTrace K B t x r β) (b : WindingTrace K B u y s γ)

def relabel_trace (ak : AnalyticOnNhd ℝ K univ) {g : Label} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : (ℝ × ℝ), a.A (g q,q.2) = q.1)
    (left : ∀ q : (ℝ × ℝ), g (a.A q,q.2) = q.1)
    (jac : ∀ z, fderiv ℝ (b.A ∘ relabel g) z (1,0) ∈ Icc (1/4) 4) :
    WideTrace (K ∘ relabel g) (a.X ∘ relabel g) (u-t) y s γ := by
  have ar : AnalyticOnNhd ℝ (relabel g) univ := fun q _ => (ag q trivial).prod analyticAt_snd
  refine a.relabel b (fun z => (ak z trivial).differentiableAt) ar ?_ ?_ ?_ ?_ jac
  · intro z
    have rev : DifferentiableAt ℝ (relabel a.A) (relabel g z) :=
      ((a.aa _ trivial).prod analyticAt_snd).differentiableAt
    have eq : relabel a.A ∘ relabel g = id := funext fun u => Prod.ext (right u) rfl
    have h := fderiv_comp z rev (ar z trivial).differentiableAt
    rw [eq,fderiv_id] at h
    apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ (relabel g) z).toLinearMap)).mp
    exact Function.LeftInverse.injective (g := fderiv ℝ (relabel a.A) (relabel g z))
      (fun v => DFunLike.congr_fun h.symm v)
  · intro z v
    have d : HasFDerivAt (relabel g)
        ((fderiv ℝ g z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      (ag z trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
    rw [d.fderiv]
    rfl
  · intro x u
    have e := left (g (x,u)+2*π,u)
    rw [a.px,right (x,u)] at e
    simpa [relabel,Prod.mk_add_mk] using e
  · intro x u
    have e := left (g (x,u),u+2*π)
    rw [a.pu,right (x,u)] at e
    simpa [relabel,Prod.mk_add_mk] using e

variable {g : Label} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
include ag right

theorem relabel_jac_ratio (z : Plane) :
    fderiv ℝ (b.A ∘ relabel g) z (1,0) =
      fderiv ℝ b.A (relabel g z) (1,0) / fderiv ℝ a.A (relabel g z) (1,0) := by
  have d : HasFDerivAt (relabel g)
      ((fderiv ℝ g z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (ag z trivial).differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  have col (f : Label) (af : AnalyticOnNhd ℝ f univ) :
      fderiv ℝ (f ∘ relabel g) z (1,0) = fderiv ℝ g z (1,0)*fderiv ℝ f (relabel g z) (1,0) := by
    rw [fderiv_comp z (af _ trivial).differentiableAt d.differentiableAt,d.fderiv]
    change fderiv ℝ f (relabel g z) (fderiv ℝ g z (1,0),0) = _
    rw [show (fderiv ℝ g z (1,0),(0:ℝ)) = fderiv ℝ g z (1,0) • ((1,0) : Plane) by simp,
      map_smul,smul_eq_mul]
  have inv := col a.A a.aa
  rw [show a.A ∘ relabel g = Prod.fst from funext right,hasFDerivAt_fst.fderiv] at inv
  change 1 = _ at inv
  rw [col b.A b.aa,eq_div_iff (show 0 < fderiv ℝ a.A (relabel g z) (1,0) from
    lt_of_lt_of_le (by norm_num) (a.jac _).1).ne',mul_right_comm,← inv,one_mul]

theorem relabel_jac (z : Plane) :
    fderiv ℝ (b.A ∘ relabel g) z (1,0) ∈ Icc (1/4) 4 := by
  rw [relabel_jac_ratio a b ag right]
  obtain ⟨al,au⟩ := a.jac (relabel g z)
  obtain ⟨bl,bu⟩ := b.jac (relabel g z)
  have pos : 0 < fderiv ℝ a.A (relabel g z) (1,0) := by linarith
  rw [mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

theorem relabel_jac_tight
    (ha : ∀ z, fderiv ℝ a.A z (1,0) ∈ Icc (3/4) (3/2))
    (hb : ∀ z, fderiv ℝ b.A z (1,0) ∈ Icc (3/4) (3/2)) (z : Plane) :
    fderiv ℝ (b.A ∘ relabel g) z (1,0) ∈ Icc (1/2) 2 := by
  rw [relabel_jac_ratio a b ag right]
  obtain ⟨al,au⟩ := ha (relabel g z)
  obtain ⟨bl,bu⟩ := hb (relabel g z)
  have pos : 0 < fderiv ℝ a.A (relabel g z) (1,0) := by linarith
  rw [mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow.Persist
