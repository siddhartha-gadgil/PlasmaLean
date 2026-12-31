/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonConstants
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonReality

/-! # Newton improvement with constants independent of the trial curve -/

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
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d : ℝ}

/-- One quantitative correction at any twist scale, separating the actual
strip loss `d` from the numerical radius `α` of the cohomological inverse. -/
theorem improve_at {s α : ℝ} (hs : 0 < s) (us : s ≤ 1) (pa : 0 < α) (le : α ≤ d)
    (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m) (pc : 0 < c)
    (a : Data P ρ X₀ Ω b₀ σ m s) (st : SmallTwist P X b σ m s)
    (freq : Inversion Ω (s*c) d α) (r : b ≤ b₀)
    (x : Curve X b) (near : Near X X₀ b σ) (p : 0 < d) (u : d ≤ 1) (w : d < b/4)
    (pe : 0 ≤ e) (sm : e ≤ σ/(2*constant m c)*(α^4*d))
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ s*e) :
    ∃ Y : ℂ → Angles, Curve Y (b-4*d) ∧ Near Y X₀ (b-4*d) (2*σ) ∧
      ∀ z : ℂ, |z.im| < b-4*d →
        ‖Y z - X z‖ ≤ constant m c*e/α^4 ∧
        ‖deriv Y z - deriv X z‖ ≤ constant m c*e/α^4/d ∧
        ‖P (Y z) - Y (z+Ω)‖ ≤ s*(constant m c*e^2/α^8) := by
  have pb : 0 < b := by linarith
  have pu : 0 < b-4*d := by linarith
  have pm' : 0 < m := by linarith
  have pf := frame_pos pm
  have po := constant_one m c
  have h : Near X X₀ b (2*σ) := by
    obtain ⟨u',v',a₁,a₂,a₃,a₄⟩ := near
    exact ⟨_,_,a₁,a₂,by linarith,a₄⟩
  obtain ⟨es,mv,sl⟩ := fits_budget ps po p u pa (le.trans u) pe sm
  have step := a.scaled_step x st hs pm pc ps unit pb r h
    ((mul_le_of_le_one_left pe us).trans_lt es) err
  have re := (a.tube X b pb r x h).reality x ps pb
  obtain ⟨Y,y⟩ := Inversion.advance freq pa le (mul_pos hs pc) step re (by unfold scale; positivity)
    (by positivity : 0 ≤ (m+2)*m) p u (by linarith) ((movement pe pa).trans mv)
  have cy : Curve Y (b-4*d) :=
    ⟨fun z hz => y.hol z (by linarith),y.real,y.periods.curve⟩
  have close (z : ℂ) (hz : |z.im| < b-4*d) :
      ‖Y z - X z‖ ≤ constant m c*e/α^4 ∧
      ‖deriv Y z - deriv X z‖ ≤ constant m c*e/α^4/d := by
    refine ⟨(y.move z (by linarith)).trans (movement pe pa),?_⟩
    refine (y.slope x.hol p (z := z) (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right (movement pe pa) p.le
  have h' := near.compose (by linarith : b-4*d ≤ b) (by positivity) (by positivity) mv sl close
  have i : b-4*d ≤ b₀ := by linarith
  have tube := a.tube Y (b-4*d) pu i cy h'
  have hit := tube.crossing cy pu pm' (fun t => a.tangent_bound unit i h' (by simpa using pu))
  refine ⟨Y,cy,h',?_⟩
  intro z hz
  refine ⟨(close z hz).1,(close z hz).2,(y.defect hit z (by linarith)).trans ?_⟩
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (final_defect m c e α) hs.le)

/-- The first-power divisor estimate applies directly to the rotation
angle. The error bound can be any nonnegative majorant on the strip. -/
theorem improve (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m) (pc : 0 < c)
    (a : Data P ρ X₀ Ω b₀ σ m) (freq : Divisors Ω c) (r : b ≤ b₀)
    (x : Curve X b) (near : Near X X₀ b σ) (p : 0 < d) (u : d ≤ 1) (w : d < b/4)
    (pe : 0 ≤ e) (sm : e ≤ σ/(2*constant m c)*d^5)
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ e) :
    ∃ Y : ℂ → Angles, Curve Y (b-4*d) ∧ Near Y X₀ (b-4*d) (2*σ) ∧
      ∀ z : ℂ, |z.im| < b-4*d →
        ‖Y z - X z‖ ≤ constant m c*e/d^4 ∧
        ‖deriv Y z - deriv X z‖ ≤ constant m c*e/d^5 ∧
        ‖P (Y z) - Y (z+Ω)‖ ≤ constant m c*e^2/d^8 := by
  have st := unit_twist ps (a.tube X b (by linarith) r x (by
    obtain ⟨u',v',a₁,a₂,a₃,a₄⟩ := near
    exact ⟨_,_,a₁,a₂,by linarith,a₄⟩)).patch
  have inv : Inversion Ω (1*c) d d := by rw [one_mul]; exact freq.inversion pc p u
  simpa only [one_mul,div_div,← pow_succ] using
    improve_at zero_lt_one le_rfl p le_rfl ps unit pm pc a st inv r x near p u w pe
      (by simpa only [← pow_succ] using sm) (fun z hz => by simpa using err z hz)

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
