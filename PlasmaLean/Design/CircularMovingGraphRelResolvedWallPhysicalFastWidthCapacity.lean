/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthFlux

/-! # Uniform warm current capacity in terms of pressure alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- No phase-space supremum or scattering coefficient enters this estimate.
Only positivity and the directional stress and number moments are used. -/
theorem capacity {s : Space →ₗ[ℝ] Space}
    (h : (calibrated z).Physical q 1 P Rₘ C j s)
    (p : 0 < q) (e : 0 ≤ P) (a : 0 ≤ η)
    (b : ∀ x, |⟪s x,x⟫| ≤ η * P * ‖x‖^2) :
    127 * ‖j‖ ≤ q * ((1+η)*P) := by
  by_cases n : j = 0
  · rw [n,norm_zero,mul_zero]
    positivity
  let m := calibrated z
  let f := m.profile q 1 P j s
  let u := ‖j‖⁻¹ • j
  have nn := norm_pos_iff.mpr n
  have k : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr nn).le,inv_mul_cancel₀ nn.ne']
  have i : ⟪j,u⟫ = ‖j‖ := by
    unfold u
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ nn.ne']
  have d : 1875000 < m.D.mass := Collision.masses.1
  have t : 1875000 < m.T.mass := Collision.masses.2.1
  have j₀ : 510 < m.E.mass := Rel.mass_bounds.1
  have d₀ := abs_le.mp (flux_le h.D m.D.mass_pos (by norm_num : (0:ℝ) ≤ 1/25000)
    (by linarith only [d]) u)
  have t₀ := abs_le.mp (flux_le h.T m.T.mass_pos (by norm_num : (0:ℝ) ≤ 1/25000)
    (by linarith only [t]) u)
  have e₀ := abs_le.mp (flux_le h.E m.E.mass_pos (by norm_num : (0:ℝ) ≤ 1/8)
    (by linarith only [j₀]) u)
  obtain ⟨cd,ct,ce⟩ := h.moments.counts
  have g := h.moments.stress u
  have r := (abs_le.mp (b u)).2
  rw [k,one_pow,mul_one] at g r
  have w : (calibrated z).number 1 P s ≤ (1+η)*P / 32 := by
    rw [Mixture.number,Moments.count,calibrated_total,one_pow,one_mul]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (trace_bound b)).2]) (by norm_num)
  have v := h.moments.current u
  rw [i] at v
  have o : 127 * (flux f.D m.D.mass u + flux f.T m.T.mass u - flux f.E m.E.mass u) ≤
      (1+η)*P := by
    dsimp only [f,m] at *
    linarith only [d₀.2,t₀.2,e₀.1,r,g,w,cd,ct,ce,mul_nonneg a e,e]
  rw [← v,mul_left_comm]
  exact mul_le_mul_of_nonneg_left o p.le

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
