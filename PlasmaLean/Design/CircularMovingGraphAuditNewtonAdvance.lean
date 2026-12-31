/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonPair
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonQuadratic

/-! # Reduction before using the real intersection hypothesis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}

structure Reduced (P : Angles → Angles) (X Y : ℂ → Angles) (q : Angles → ℂ)
    (Ω b σ M K γ e J L : ℝ) (r : ℝ := σ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b-2*σ → DifferentiableAt ℂ Y z
  real : ∀ t : ℝ, RealPair (Y t)
  periods : Periods P Y q
  move : ∀ z : ℂ, |z.im| < b-2*σ → ‖Y z - X z‖ ≤ stepRadius M K e r
  defect : Crossing (RotationSeries.residual P Y Ω) L → ∀ z : ℂ, |z.im| < b-2*σ →
    ‖RotationSeries.residual P Y Ω z‖ ≤ γ*nonlinearCost M K L J*e^2/r^8

theorem Inversion.advance {L r : ℝ} (a : Inversion Ω γ σ r)
    (pr : 0 < r) (le : r ≤ σ) (pg : 0 < γ)
    (h : StepData P X q Ω b M K γ e J R)
    (real : Reality P X q) (pe : 0 ≤ e) (pl : 0 ≤ L)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) (fits : stepRadius M K e r ≤ R) :
    ∃ Y, Reduced P X Y q Ω b σ M K γ e J L r := by
  have ur := le.trans u
  have pm := h.one
  have sub : b-2*σ ≤ b-σ := by linarith
  have sub' : b-2*σ ≤ b := by linarith
  have small (z : ℂ) (hz : |z.im| < b) : ‖RotationSeries.residual P X Ω z‖ ≤ γ*e :=
    (h.small z hz).trans (div_le_self (by positivity) (by nlinarith [one_le_pow₀ pm (n := 4)]))
  obtain ⟨f,g,t⟩ := h.bands

  obtain ⟨η,ξ,rη,rξ,bη,bξ,dy,dx⟩ :=
    Inversion.triangular a pr ur pg (fun x => (real.forcing_real Ω x).1) (fun x => (real.forcing_real Ω x).2)
      (real.torsion_real Ω) pe h.pk p lt f g t h.mean
  have fr := h.frame pr ur small
  have red : b-2*σ ≤ b-2*r := by linarith
  have move (z : ℂ) (hz : |z.im| < b-2*σ) :=
    h.displacement (hz.trans_le sub') pe pr ur (bξ.bound z hz) (bη.bound z (hz.trans_le sub))
  refine ⟨update X (moving X q) ξ η,⟨?_,real.update_real rξ rη,
    h.periods.updated bξ.per bη.per,?_,?_⟩⟩
  · intro z hz
    exact h.update_hol h.dq (hz.trans_le sub') (bξ.hol z hz) (bη.hol z (hz.trans_le sub))
  · intro z hz
    rw [update,add_sub_cancel_left]
    exact move z hz
  · intro graph
    exact graph.quadratic pg h.pk pr ur (sub_pos.mpr lt)
      (by positivity : 0 ≤ M^4) (by positivity : 0 ≤ 3*M^4) pl
      ⟨fun z hz => fr.defect z (hz.trans_le red),fun z hz => fr.first z (hz.trans_le red),
        fun z hz => fr.second z (hz.trans_le red)⟩
      (h.vertical (sub_pos.mpr lt) sub') bξ.bound (bη.restrict sub).bound
      dx dy (fun z hz => h.taylor (hz.trans_le sub') pg.le pr fits (move z hz))

theorem advance {L : ℝ} (a : Divisors Ω γ) (pg : 0 < γ)
    (h : StepData P X q Ω b M K γ e J R)
    (real : Reality P X q) (pe : 0 ≤ e) (pl : 0 ≤ L)
    (p : 0 < σ) (u : σ ≤ 1) (lt : 2*σ < b) (fits : stepRadius M K e σ ≤ R) :
    ∃ Y, Reduced P X Y q Ω b σ M K γ e J L := by
  exact Inversion.advance (a.inversion pg p u) p le_rfl pg h real pe pl p u lt fits

variable {Y : ℂ → Angles} {L r : ℝ}

theorem Reduced.slope (h : Reduced P X Y q Ω b σ M K γ e J L r)
    (hx : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z) (p : 0 < σ)
    {z : ℂ} (hz : |z.im| < b-3*σ) :
    ‖deriv Y z - deriv X z‖ ≤ stepRadius M K e r / σ := by
  have diff (t : ℂ) (ht : |t.im| < b-2*σ) : DifferentiableAt ℂ (fun u => Y u - X u) t :=
    (h.hol _ ht).sub (hx _ (by linarith))
  have d := strip_deriv p diff h.move (z := z) (by linarith)
  rw [deriv_fun_sub (h.hol _ (by linarith)) (hx _ (by linarith))] at d
  exact d



end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
