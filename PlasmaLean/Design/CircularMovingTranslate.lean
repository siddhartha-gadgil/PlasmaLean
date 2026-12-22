/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDomain

/-! # Translation of the momentum by an analytic potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real

variable {H V : Ham} {m M l L ω b β c : ℝ} {F : Label}

def shiftH (F : Label) (H : Ham) : Ham :=
  fun z p => fderiv ℝ F z (0,1) + H z (p + fderiv ℝ F z (1,0))

def shiftV (F : Label) (V : Ham) : Ham :=
  fun z p => V z (p + fderiv ℝ F z (1,0))

def shiftPhase (F : Label) (p : Phase) : Phase :=
  (p.1,p.2 + fderiv ℝ F p.1 (1,0))

theorem shift_partial (af : AnalyticOnNhd ℝ F univ) (v : ℝ × ℝ) :
    AnalyticOnNhd ℝ (fun p : Phase => fderiv ℝ F p.1 v) univ := by
  intro p _
  exact ((af p.1 trivial).fderiv.contDiffAt.clm_apply
    (contDiffAt_const (c := v))).analyticAt.comp analyticAt_fst

theorem analytic_shiftPhase (af : AnalyticOnNhd ℝ F univ) :
    AnalyticOnNhd ℝ (shiftPhase F) univ :=
  fun p hp => analyticAt_fst.prod (analyticAt_snd.add (shift_partial af (1,0) p hp))

theorem analytic_shiftH (af : AnalyticOnNhd ℝ F univ) {S : Set Phase}
    (a : AnalyticOnNhd ℝ (Function.uncurry H) S) :
    AnalyticOnNhd ℝ (Function.uncurry (shiftH F H)) (shiftPhase F ⁻¹' S) :=
  fun p hp => (shift_partial af (0,1) p trivial).add
    ((a _ hp).comp (analytic_shiftPhase af p trivial))

theorem analytic_shiftV (af : AnalyticOnNhd ℝ F univ) {S : Set Phase}
    (a : AnalyticOnNhd ℝ (Function.uncurry V) S) :
    AnalyticOnNhd ℝ (Function.uncurry (shiftV F V)) (shiftPhase F ⁻¹' S) :=
  fun p hp => (a _ hp).comp (analytic_shiftPhase af p trivial)

def Domain.shift (U : Domain H V m M) (af : AnalyticOnNhd ℝ F univ) :
    Domain (shiftH F H) (shiftV F V) m M where
  S := shiftPhase F ⁻¹' U.S
  closed := U.closed.preimage (analytic_shiftPhase af).continuous
  energy := (shift_partial af (0,1)).continuous.continuousOn.add
    (U.energy.comp (analytic_shiftPhase af).continuous.continuousOn (mapsTo_preimage _ _))
  velocity := U.velocity.comp (analytic_shiftPhase af).continuous.continuousOn (mapsTo_preimage _ _)
  segment := by
    intro z x y hx hy u hu
    apply U.segment z (x+fderiv ℝ F z (1,0)) (y+fderiv ℝ F z (1,0)) hx hy
    change u+fderiv ℝ F z (1,0) ∈ _
    rw [mem_uIcc] at hu ⊢
    rcases hu with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  diff := by
    intro z x hx
    have d := U.diff z (x + fderiv ℝ F z (1,0)) hx
    simpa only [mul_one] using! (d.comp x ((hasDerivAt_id' x).add_const
      (fderiv ℝ F z (1,0)))).const_add (fderiv ℝ F z (0,1))
  curv := by
    intro z x hx
    obtain ⟨d,hd,bd⟩ := U.curv z (x + fderiv ℝ F z (1,0)) hx
    refine ⟨d,?_,bd⟩
    simpa only [mul_one] using! hd.comp x ((hasDerivAt_id' x).add_const (fderiv ℝ F z (1,0)))

structure AffinePotential (F : Label) (β c : ℝ) : Prop where
  an : AnalyticOnNhd ℝ F univ
  fa : ∀ x y, F (x+2*π,y) = F (x,y)+2*π*β
  fu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c

namespace AffinePotential
variable (h : AffinePotential F β c)

def unshift (g : TiltGraph (shiftH F H) (shiftV F V) l L ω b) :
    TiltGraph H V l L ω (b+β) where
  F := g.F + F
  A := g.A
  c := g.c + c
  cf := g.cf.add h.an.contDiff
  ca := g.ca
  fa := by intro x y; simp only [Pi.add_apply,g.fa,h.fa]; ring
  fu := by intro x y; simp only [Pi.add_apply,g.fu,h.fu]; ring
  pa := g.pa
  pu := g.pu
  bound := g.bound
  hj := by
    intro z
    have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.add
      (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
    rw [d,add_apply,add_apply,g.hj,shiftH]
    ring
  flow := by
    intro z
    have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.add
      (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
    rw [d,add_apply]
    exact g.flow z

def shift (g : TiltGraph H V l L ω b) :
    TiltGraph (shiftH F H) (shiftV F V) l L ω (b-β) where
  F := g.F - F
  A := g.A
  c := g.c - c
  cf := g.cf.sub h.an.contDiff
  ca := g.ca
  fa := by intro x y; simp only [Pi.sub_apply,g.fa,h.fa]; ring
  fu := by intro x y; simp only [Pi.sub_apply,g.fu,h.fu]; ring
  pa := g.pa
  pu := g.pu
  bound := g.bound
  hj := by
    intro z
    have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.sub
      (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
    rw [d,sub_apply,sub_apply,g.hj,shiftH,sub_add_cancel]
    ring
  flow := by
    intro z
    have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.sub
      (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
    rw [d,sub_apply,shiftV,sub_add_cancel]
    exact g.flow z

theorem unshift_mom (g : TiltGraph (shiftH F H) (shiftV F V) l L ω b) (z : ℝ × ℝ) :
    (h.unshift g).mom z = g.mom z + fderiv ℝ F z (1,0) := by
  have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.add
    (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (g.F + F) z (1,0) = _
  rw [d,add_apply]
  rfl

theorem shift_mom (g : TiltGraph H V l L ω b) (z : ℝ × ℝ) :
    (h.shift g).mom z = g.mom z - fderiv ℝ F z (1,0) := by
  have d := ((g.cf.differentiable one_ne_zero z).hasFDerivAt.sub
    (h.an z trivial).differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (g.F - F) z (1,0) = _
  rw [d,sub_apply]
  rfl

theorem unshift_inside (U : Domain H V m M)
    (g : TiltGraph (shiftH F H) (shiftV F V) l L ω b)
    (inside : ∀ z, (z,g.mom z) ∈ (U.shift h.an).S) :
    ∀ z, (z,(h.unshift g).mom z) ∈ U.S := by
  intro z
  rw [h.unshift_mom]
  exact inside z

theorem shift_inside (U : Domain H V m M) (g : TiltGraph H V l L ω b)
    (inside : ∀ z, (z,g.mom z) ∈ U.S) :
    ∀ z, (z,(h.shift g).mom z) ∈ (U.shift h.an).S := by
  intro z
  change (z,(h.shift g).mom z + fderiv ℝ F z (1,0)) ∈ U.S
  rw [h.shift_mom,sub_add_cancel]
  exact inside z

theorem unshift_analytic (g : TiltGraph (shiftH F H) (shiftV F V) l L ω b)
    (af : AnalyticOnNhd ℝ g.F univ) (aa : AnalyticOnNhd ℝ g.A univ) :
    AnalyticOnNhd ℝ (h.unshift g).F univ ∧ AnalyticOnNhd ℝ (h.unshift g).A univ :=
  ⟨af.add h.an,aa⟩

theorem shift_analytic (g : TiltGraph H V l L ω b)
    (af : AnalyticOnNhd ℝ g.F univ) (aa : AnalyticOnNhd ℝ g.A univ) :
    AnalyticOnNhd ℝ (h.shift g).F univ ∧ AnalyticOnNhd ℝ (h.shift g).A univ :=
  ⟨af.sub h.an,aa⟩

end AffinePotential

theorem shift_zero {a : ℝ}
    (hj : ∀ z, fderiv ℝ F z (0,1) = -H z (fderiv ℝ F z (1,0)))
    (flow : ∀ z, V z (fderiv ℝ F z (1,0)) = a) (z : ℝ × ℝ) :
    shiftH F H z 0 = 0 ∧ shiftV F V z 0 = a := by
  simp [shiftH,shiftV,hj,flow]

end PlasmaLean.Circular.CoilControl.Newton
