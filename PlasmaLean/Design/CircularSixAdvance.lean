/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameAdvance
public import PlasmaLean.Design.CircularSixQuadratic

/-! # An analytic correction in a tube with transported inverse area density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}

theorem StepData.advance_six {L : ℝ} (pg : 0 < γ) (lb : ∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor Ω k‖)
    (h : StepData P X q Ω b M K γ e J R)
    (real : Reality P X q) (pe : 0 ≤ e) (pl : 0 ≤ L)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) (fits : stepRadius M K e (budget σ) ≤ R) :
    ∃ Y, Correction P X Y q Ω (b-2*σ+2*budget σ) (budget σ) M K γ e J L := by
  obtain ⟨pd,ds,_⟩ := budget_bounds p u
  have du := ds.trans u
  have pm := h.one
  have sub : b-2*σ ≤ b-σ := by linarith
  have sub' : b-2*σ ≤ b := by linarith
  have small (z : ℂ) (hz : |z.im| < b) : ‖residual P X Ω z‖ ≤ γ*e :=
    (h.small z hz).trans (div_le_self (by positivity) (by nlinarith [one_le_pow₀ pm (n := 4)]))
  obtain ⟨f,g,t⟩ := h.bands
  have fr := h.frame pd du small
  have red : b-2*σ ≤ b-2*budget σ := by linarith
  obtain ⟨η,ξ,rη,rξ,_,bη,bξ,result⟩ :=
    quadratic_six pg lb (fun x => (real.forcing_real Ω x).1) (fun x => (real.forcing_real Ω x).2)
      (real.torsion_real Ω) pe h.pk p u lt (by positivity : 0 ≤ M^4) (by positivity : 0 ≤ 3*M^4) pl
      f g t h.mean ⟨fun z hz => fr.defect z (hz.trans_le red),
        fun z hz => fr.first z (hz.trans_le red),fun z hz => fr.second z (hz.trans_le red)⟩ (h.vertical (sub_pos.mpr lt) sub')
      (J := J*(radiusCost M K)^2)
  have move (z : ℂ) (hz : |z.im| < b-2*σ) :=
    h.displacement (hz.trans_le sub') pe pd du (bξ.bound z hz) (bη.bound z (hz.trans_le sub))
  refine ⟨update X (moving X q) ξ η,⟨?_,real.update_real rξ rη,
    h.periods.updated bξ.per bη.per,?_,?_⟩⟩
  · intro z hz
    rw [add_sub_cancel_right] at hz
    exact h.update_hol h.dq (hz.trans_le sub') (bξ.hol z hz) (bη.hol z (hz.trans_le sub))
  · intro z hz
    rw [add_sub_cancel_right] at hz
    rw [update,add_sub_cancel_left]
    exact move z hz
  · rw [add_sub_cancel_right]
    intro graph
    apply result graph
    exact fun z hz => h.taylor (hz.trans_le sub') pg.le pd fits (move z hz)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
