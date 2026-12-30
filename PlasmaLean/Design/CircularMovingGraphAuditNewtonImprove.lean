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
  have pb : 0 < b := by linarith
  have pu : 0 < b-4*d := by linarith
  have pm' : 0 < m := by linarith
  have pf := frame_pos pm
  have po := constant_one m c
  have h : Near X X₀ b (2*σ) := by
    obtain ⟨u',v',a₁,a₂,a₃,a₄⟩ := near
    exact ⟨_,_,a₁,a₂,by linarith,a₄⟩
  obtain ⟨es,mv,sl⟩ := fits ps po p u pe sm
  have st := a.step x pm pc ps unit pb r h es err
  have re := (a.tube X b pb r x h).reality x ps pb
  obtain ⟨Y,y⟩ := advance freq pc st re (by unfold scale; positivity)
    (by positivity : 0 ≤ (m+2)*m) p u (by linarith) ((movement pe p).trans mv)
  have cy : Curve Y (b-4*d) :=
    ⟨fun z hz => y.hol z (by linarith),y.real,y.periods.curve⟩
  have close (z : ℂ) (hz : |z.im| < b-4*d) :
      ‖Y z - X z‖ ≤ constant m c*e/d^4 ∧
      ‖deriv Y z - deriv X z‖ ≤ constant m c*e/d^5 := by
    refine ⟨(y.move z (by linarith)).trans (movement pe p),?_⟩
    refine (y.slope x.hol p (z := z) (by linarith)).trans ?_
    rw [show (5:ℕ) = 4+1 by rfl,pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (movement pe p) p.le
  have h' := near.compose (by linarith : b-4*d ≤ b) (by positivity) (by positivity) mv sl close
  have i : b-4*d ≤ b₀ := by linarith
  have tube := a.tube Y (b-4*d) pu i cy h'
  have hit := tube.crossing cy pu pm' (fun t => a.tangent_bound unit i h' (by simpa using pu))
  refine ⟨Y,cy,h',?_⟩
  intro z hz
  exact ⟨(close z hz).1,(close z hz).2,
    (y.defect hit z (by linarith)).trans (final_defect m c e d)⟩


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
