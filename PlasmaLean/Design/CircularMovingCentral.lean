/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStack

/-! # The graph of a prescribed trace at the central moving surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric Real

open Set PlasmaLean.Circular.Construction.Flow Persist
open scoped RealInnerProductSpace

structure WideTrace (K B : Map3) (t x r b : ℝ) where
  F : Label
  A : Label
  X : Map3
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  aa : AnalyticOnNhd ℝ A univ
  ax : AnalyticOnNhd ℝ X univ
  fx : ∀ a u, F (a+2*π,u) = F (a,u)+2*π*b
  fu : ∀ a u, F (a,u+2*π) = F (a,u)+2*π*c
  px : ∀ a u, A (a+2*π,u) = A (a,u)+2*π
  pu : ∀ a u, A (a,u+2*π) = A (a,u)
  jac : ∀ z, fderiv ℝ A z (1,0) ∈ Icc (1/4) 4
  xa : ∀ a u, X (a+2*π,u) = X (a,u)
  xu : ∀ a u, X (a,u+2*π) = X (a,u)
  dual : ∀ z v, ⟪X z,fderiv ℝ K z v⟫ = fderiv ℝ F z v
  jump : ∀ z, ‖X z‖^2 = ‖B z‖^2 + 2*t
  flow : ∀ z, ∃ v w : ℝ, r ≤ w ∧ fderiv ℝ K z (v,w) = X z ∧ fderiv ℝ A z (v,w) = x*w

variable {K B : Map3} {t y r b : ℝ}

theorem WideTrace.tilt (tr : WideTrace K B t y r b)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) (pr : 0 < r) :
    ∃ G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/4) 4 y b,
      G.F = tr.F ∧ G.A = tr.A ∧ ∀ s : ℝ, 0 ≤ s → s ≤ r →
        ∀ z, (z,G.mom z) ∈ (induced K B).safe t s := by
  let g := induced K B
  have step (z) :
      let p := fderiv ℝ tr.F z (1,0)
      let q := fderiv ℝ tr.F z (0,1)
      q = -g.H t z p ∧
      fderiv ℝ tr.A z (0,1) + g.V t z p * fderiv ℝ tr.A z (1,0) = y ∧
      r^2 ≤ g.disc t z p := by
    intro p q
    obtain ⟨v,w,hw,hv,ha⟩ := tr.flow z
    have pw := pr.trans_le hw
    have grad : surfaceGrad K tr.F z = tr.X z := by
      obtain ⟨⟨u,e⟩,dual⟩ := surfaceGrad_spec (F := tr.F) (imm z)
      have orth : ⟪surfaceGrad K tr.F z - tr.X z,fderiv ℝ K z (u-(v,w))⟫ = 0 := by
        rw [inner_sub_left,dual,tr.dual,sub_self]
      rw [map_sub,e,hv] at orth
      exact sub_eq_zero.mp (inner_self_eq_zero.mp orth)
    have co : components g tr.F z = (v,w) :=
      imm z ((induced_gradient K B tr.F z).trans (grad.trans hv.symm))
    have ea : g.a z*p + g.b z*q = v := congrArg Prod.fst co
    have eb : g.b z*p + g.c z*q = w := congrArg Prod.snd co
    have en : g.energy z p q = g.level t z := by
      rw [induced_energy tr.F (imm z),grad,tr.jump]
      simp [g,MetricData.level,induced]
    obtain ⟨disc,_,_,hh,vv⟩ := g.branch_of_energy ((induced_pos (B := B) imm).1 z) en
      (eb.symm ▸ pw)
    rw [ea,eb] at vv
    rw [eb] at disc
    refine ⟨by rw [hh,neg_neg],?_,disc.symm ▸ pow_le_pow_left₀ pr.le hw 2⟩
    rw [vv]
    rw [show (v,w) = v • ((1,0) : ℝ × ℝ) + w • ((0,1) : ℝ × ℝ) by simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ha
    field_simp
    linarith
  refine ⟨⟨tr.F,tr.A,tr.c,tr.af.contDiff,tr.aa.contDiff,tr.fx,tr.fu,tr.px,tr.pu,tr.jac,
    fun z => (step z).1,fun z => (step z).2.1⟩,rfl,rfl,?_⟩
  intro s ps sr z
  exact (pow_le_pow_left₀ ps sr 2).trans (step z).2.2

theorem MetricSheet.central_trace {m M β : ℝ} (S : MetricSheet t m M β)
    (eq : S.g = induced K B) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (tr : WideTrace K B t y r b) (le : S.r ≤ r) : (∃ G : TiltGraph (S.g.H t) (S.g.V t) (1/4) 4 y b, ∀ z, (z,G.mom z) ∈ S.U.S) := by
  obtain ⟨G,_,_,inside⟩ := tr.tilt imm (S.pos.trans_le le)
  have ok : ∃ H : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/4) 4 y b,
      ∀ z, (z,H.mom z) ∈ (induced K B).safe t S.r := ⟨G,inside S.r S.pos.le le⟩
  rw [← eq,← S.safe] at ok
  exact ok

end PlasmaLean.Circular.CoilControl.Newton
