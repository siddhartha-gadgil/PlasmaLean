/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLinked

/-! # Outer jump pressures force a nonzero linked winding current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Metric Real
open scoped Interval RealInnerProductSpace ContDiff
open Vacuum Stress Forms PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
namespace Conduction

variable {K : Set Space} {l μ p q : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {H : Space → Space} {v : TraceVacuum l j A B D E}

/-- Signed linked winding current, measured by the toroidal circulation
of the incident field alone. The two plasma sheet corrections are not
included. -/
def linked (v : TraceVacuum l j A B D E) (H : Space → Space) (μ : ℝ) :=
  toroidalPeriod H v.S v.w 0 / μ

theorem incident_lower (a : AtPressure μ p q v H)
    (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y)) :
    ∃ u : AnglePoint, |v.S u.1 u.2| * (l * ‖E u‖) ≤
      |toroidalPeriod H v.S v.w 0 / (2*π)| := by
  obtain ⟨Ω,vac,sub,ej⟩ := a.2.2.1
  have mem (u) := sub (v.dom.outside (mem_range_self u)).2
  have grad (u) := v.correction.grad (torusMap v.S v.w u)
    (fun h => pathComponentIn_subset h (mem_range_self u))
  have ext (u) : (H + v.correction.Y) (torusMap v.S v.w u) = l • E u := by
    have ev (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
    have e := v.trace₄ u
    rw [ev] at e
    exact e
  obtain ⟨u,b⟩ := linked_lower v.dom.outer vac mem v.correction.cu grad zero
    (fun u => by rw [ext]; exact v.tangent₄ u)
  rw [ext,norm_smul,Real.norm_of_nonneg a.1.le] at b
  exact ⟨u,b⟩

/-- A lower bound using both the normalized shell field and the pressure
jump. Its only geometric input is cylindrical clearance of the outer
surface. In particular no parameter derivative estimates are required. -/
theorem pressure_lower (a : AtPressure μ p q v H)
    (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    (pm : 0 < μ) {r b : ℝ} (pb : 0 ≤ b)
    (clear : ∀ u : AnglePoint, r ≤ |v.S u.1 u.2|)
    (low : ∀ u, b ≤ ‖D u‖) :
    2*π*r*√((l*b)^2 + 2*μ*q) / μ ≤ |linked v H μ| := by
  obtain ⟨u,h⟩ := incident_lower a zero
  have jump := a.2.2.2.2 u
  have pl := a.1
  have e : (l*‖E u‖)^2 = (l*‖D u‖)^2 + 2*μ*q := by
    rw [mul_pow,mul_pow]
    field_simp at jump
    linarith
  have k : √((l*b)^2 + 2*μ*q) ≤ l*‖E u‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [e]; gcongr; exact low _⟩
  have m := (mul_le_mul (clear u) k (Real.sqrt_nonneg _) (abs_nonneg _)).trans h
  rw [abs_div,abs_of_pos two_pi_pos,le_div_iff₀ two_pi_pos] at m
  rw [linked,abs_div,abs_of_pos pm]
  apply div_le_div_of_nonneg_right _ pm.le
  exact (show 2*π*r*√((l*b)^2 + 2*μ*q) = r*√((l*b)^2 + 2*μ*q)*(2*π) by ring).le.trans m

theorem amplitude_lower (a : AtPressure μ p q v H)
    (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    (pm : 0 < μ) (pq : 0 ≤ q) {r b : ℝ} (pr : 0 ≤ r) (pb : 0 ≤ b)
    (clear : ∀ u : AnglePoint, r ≤ |v.S u.1 u.2|)
    (low : ∀ u, b ≤ ‖D u‖) :
    (2*π*r*b / μ) * l ≤ |linked v H μ| := by
  have pl := a.1
  apply le_trans _ (pressure_lower a zero pm pb clear low)
  rw [div_mul_eq_mul_div,mul_assoc _ b l,mul_comm b l]
  gcongr
  exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)))


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
