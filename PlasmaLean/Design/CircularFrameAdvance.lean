/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameMove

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

def divisorScale (τ s : ℝ) := s^2 * (|τ|/(4*π))

structure Correction (P : Angles → Angles) (X Y : ℂ → Angles) (q : Angles → ℂ)
    (Ω b σ M K γ e J L : ℝ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b-2*σ → DifferentiableAt ℂ Y z
  real : ∀ t : ℝ, RealPair (Y t)
  periods : Periods P Y q
  move : ∀ z : ℂ, |z.im| < b-2*σ → ‖Y z - X z‖ ≤ stepRadius M K e σ
  defect : GraphTrace P Y Ω L → ∀ z : ℂ, |z.im| < b-2*σ →
    ‖residual P Y Ω z‖ ≤ γ*nonlinearCost M K L J*e^2/σ^8

theorem StepData.advance {τ s r L : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : StepData P X q (shift τ s r) b M K (divisorScale τ s) e J R)
    (real : Reality P X q) (pe : 0 ≤ e) (pl : 0 ≤ L)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) (fits : stepRadius M K e σ ≤ R) :
    ∃ Y, Correction P X Y q (shift τ s r) b σ M K (divisorScale τ s) e J L := by
  let Ω := shift τ s r
  let γ := divisorScale τ s
  have pg : 0 < γ := by unfold γ divisorScale; positivity
  have pm := h.one
  have sub : b-2*σ ≤ b-σ := by linarith
  have sub' : b-2*σ ≤ b := by linarith
  have small (z : ℂ) (hz : |z.im| < b) : ‖residual P X Ω z‖ ≤ γ*e :=
    (h.small z hz).trans (div_le_self (by positivity) (by nlinarith [one_le_pow₀ pm (n := 4)]))
  obtain ⟨f,g,t⟩ := h.bands
  obtain ⟨η,ξ,rη,rξ,_,bη,bξ,_,result⟩ :=
    quadratic hf ht hs (fun x => (real.forcing_real Ω x).1) (fun x => (real.forcing_real Ω x).2)
      (real.torsion_real Ω) pe h.pk p u lt (by positivity : 0 ≤ M^4) (by positivity : 0 ≤ 3*M^4) pl
      f g t h.mean (h.frame p u small) (h.vertical (sub_pos.mpr lt) sub')
      (J := J*(radiusCost M K)^2)
  have move (z : ℂ) (hz : |z.im| < b-2*σ) :=
    h.displacement (hz.trans_le sub') pe p u (bξ.bound z hz) (bη.bound z (hz.trans_le sub))
  refine ⟨update X (moving X q) ξ η,⟨?_,real.update_real rξ rη,
    h.periods.updated bξ.per bη.per,?_,?_⟩⟩
  · intro z hz
    exact h.update_hol h.dq (hz.trans_le sub') (bξ.hol z hz) (bη.hol z (hz.trans_le sub))
  · intro z hz
    rw [update,add_sub_cancel_left]
    exact move z hz
  · intro graph
    apply result graph
    exact fun z hz => h.taylor (hz.trans_le sub') pg.le p fits (move z hz)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
