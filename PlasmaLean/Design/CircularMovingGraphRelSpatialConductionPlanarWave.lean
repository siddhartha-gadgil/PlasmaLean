/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionSection
public import PlasmaLean.Design.CircularMovingGraphPlanarFields
public import PlasmaLean.Design.CircularMovingGraphRelPerturbProfile
public import PlasmaLean.Design.CircularMovingGraphRelLaunchBall

/-! # Planar Maxwell Riemann fan and relativistic velocity response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}

/-- The planar normal is e₂ and the quantity tested is tangential
current along e₁. -/
def step (X Y : Space) (x : ℝ) : Space := if x ≤ 0 then X else Y

def fanE (X Y : Space) : Space := !₂[(X 1 - Y 1)/2,(Y 0 - X 0)/2,0]
def fanB (X Y : Space) : Space := !₂[(X 0 + Y 0)/2,(X 1 + Y 1)/2,0]

theorem fan (X Y : Space) {x : ℝ} (lo : -t < x) (hi : x < t) :
    Planar.Line.electric (step X Y) 0 (t,x) = fanE X Y ∧
    Planar.Line.magnetic (step X Y) 0 (t,x) = fanB X Y := by
  have u : x-t ≤ 0 := by linarith
  have v : ¬ x + t ≤ 0 := by linarith
  constructor <;> ext i <;> fin_cases i <;>
    simp [Planar.Line.electric,Planar.Line.magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,Planar.Line.normal,Planar.Line.mode,driven,
      step,fanE,fanB,u,v] <;> ring

/-- Momentum derivative of the relativistic velocity observable
applied to the unit-charge Lorentz force, measured in direction e₁. -/
def response (m : ℝ) (E B p : Space) :=
  fderiv ℝ (V m) p (E + cross (V m p) B) 1

theorem inverse_deriv (hm : 0 < m) (p v : Space) :
    fderiv ℝ (fun y => (H m y)⁻¹) p v = -⟪p,v⟫ / (H m p)^3 := by
  have hp := hm.trans_le (energy_mass m p)
  have d := (((hasFDerivAt_id (𝕜 := ℝ) p).norm_sq).const_add (m^2)).sqrt (by positivity)
  have r := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p d
  unfold H at *
  erw [r.fderiv]
  simp
  field_simp

theorem response_eq (hm : 0 < m) (p E B : Space) (he : E 2 = 0) (hb : B 2 = 0) :
    response m E B p = ((1-(V m p 1)^2) * E 1 - V m p 0 * V m p 1 * E 0 +
      V m p 2 * B 0) / H m p := by
  rw [response,velocity_deriv hm,inverse_deriv hm]
  have hp := hm.trans_le (energy_mass m p)
  have c : ⟪p,cross (V m p) B⟫ = 0 := by
    have e : H m p • V m p = p := smul_inv_smul₀ hp.ne' _
    calc
      _ = ⟪H m p • V m p,cross (V m p) B⟫ := by rw [e]
      _ = 0 := by rw [real_inner_smul_left,inner_cross_left_self,mul_zero]
  rw [inner_add_right,c,add_zero]
  have e : ⟪p,E⟫ = p 0*E 0 + p 1*E 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,he,mul_comm]
  rw [e]
  change ((H m p)⁻¹ * (E 1 + ((V m p 2)*B 0-(V m p 0)*B 2))) +
    (-(p 0*E 0+p 1*E 1)/(H m p)^3)*p 1 = _
  rw [hb]
  simp only [V,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
