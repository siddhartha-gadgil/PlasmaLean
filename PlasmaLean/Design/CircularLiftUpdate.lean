/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportNext


/-! # The corrected labels realize the full state update -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open JetData ContinuousLinearMap

def updateX (X J : Angular) (b : Sources) (ω : ℝ) : Angular :=
  fun z => X z + J z*b.xi ω z

def updateW (W J P : Angular) (b : Sources) (ω : ℝ) : Angular :=
  fun z => W z + P z*J z*b.xi ω z + b.v ω z + b.beta ω*z.1 + b.kappa ω*z.2

def readState (X W : Angular) (z : Angles) : State5 :=
  (X z,fderiv ℂ X z (0,1),fderiv ℂ X z (1,0),fderiv ℂ W z (0,1),fderiv ℂ W z (1,0))

theorem Regular.read_update {p : Scale} {b : Sources} {j : Angles → JetData}
    {L : ℝ} (h : Regular p b j L) {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ))
    {X W : Angular} (dx : DifferentiableAt ℂ X z) (dw : DifferentiableAt ℂ W z)
    (state : readState X W z = (j z).base) :
    readState (updateX X (fun w => (j w).J) b p.ω)
      (updateW W (fun w => (j w).J) (fun w => (j w).P) b p.ω) z =
      (j z).base + (j z).delta (b.step p.ω z) := by
  have mid : z ∈ strip (p.s-p.σ) := smaller (sub_le_self _ p.hs.le) hz
  have out : z ∈ strip p.s := smaller (sub_le_self _ p.hs.le) mid
  have dj := (h.J.hol z out).hasFDerivAt
  have dp := (h.P.hol z out).hasFDerivAt
  have di := (h.valid.winding.1.hol z hz).hasFDerivAt
  have dv := (h.valid.energy.1.hol z mid).hasFDerivAt
  have xx := dx.hasFDerivAt.fun_add (dj.fun_mul di)
  have ww := (((dw.hasFDerivAt.fun_add ((dp.fun_mul dj).fun_mul di)).fun_add dv).fun_add
    (hasFDerivAt_fst.const_mul (b.beta p.ω))).fun_add (hasFDerivAt_snd.const_mul (b.kappa p.ω))
  simp only [readState,base,Prod.mk.injEq] at state
  obtain ⟨x,xu,xa,wu,wa⟩ := state
  unfold readState updateX updateW
  rw [xx.fderiv,ww.fderiv]
  simp only [base,delta,dX,dXu,dJ,dWa,dWu,Sources.step,Sources.va,Prod.mk_add_mk,
    Prod.mk.injEq,add_apply,smul_apply,smul_eq_mul,(show ∀ w : Angles, fst ℂ ℂ ℂ w = w.1 from fun _ => rfl),
    (show ∀ w : Angles, snd ℂ ℂ ℂ w = w.2 from fun _ => rfl),
    x,xu,xa,wu,wa,← h.Ja z out,← h.Ju z out,← h.Pa z out,← h.Pu z out]
  exact ⟨trivial,by ring,by ring,by ring,by ring⟩

end PlasmaLean.Circular.CoilControl.Newton
