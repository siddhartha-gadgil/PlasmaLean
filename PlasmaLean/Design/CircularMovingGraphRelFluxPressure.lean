/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHazardRate
public import PlasmaLean.Design.CircularMovingGraphRelLaunchBudget
public import PlasmaLean.Design.CircularMovingGraphRelThermal


/-! # Actual pressure observables of the incident fuel pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

/-- Half the momentum-velocity product of the two incident fuels. -/
def incidentU (θ : ℝ) (p : Space × Space) :=
  energyAt θ p.1 / Collision.gamma (scaled Bosch.D θ p.1) +
  energyAt θ p.2 / Collision.gamma (scaled Bosch.Tm θ p.2)

theorem scaled_pressure {m : ℝ} (pm : 0 < m) (pt : 0 < θ) (z : Space) :
    energyAt θ z / Collision.gamma (scaled m θ z) =
      pressureAt (restEnergy m) (Collision.K (restEnergy m) (scaled m θ z)) := by
  let u := scaled m θ z
  let M := restEnergy m
  have h : 0 < M := by unfold M restEnergy; positivity
  have s : (M+Collision.K M u)^2 = M^2 + M^2*‖u‖^2 := by
    rw [Collision.K,show M + M*(Collision.gamma u-1) = M*Collision.gamma u by ring,
      mul_pow,Collision.gamma_sq]
    ring
  rw [← scaled_energy pm pt z,(mass_shell s).1]
  change M*‖u‖^2 / 2 / Collision.gamma u = _
  rw [Collision.K,show M + M*(Collision.gamma u-1) = M*Collision.gamma u by ring]
  have p : 0 < Collision.gamma u := zero_lt_one.trans_le (Collision.gamma_ge _)
  field_simp

theorem incident_pressure (pt : 0 < θ) (p : Space × Space) :
    incidentU θ p =
      pressureAt Collision.D (Collision.K Collision.D (scaled Bosch.D θ p.1)) +
      pressureAt Collision.T (Collision.K Collision.T (scaled Bosch.Tm θ p.2)) := by
  rw [incidentU,scaled_pressure (by norm_num [Bosch.D] : 0 < Bosch.D) pt,
    scaled_pressure (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) pt]
  rfl

theorem incident_measurable (θ : ℝ) : Measurable (incidentU θ) := by
  unfold incidentU energyAt Collision.gamma scaled
  fun_prop

private theorem partU {m : ℝ} (pm : 0 < m) (h : 1875000 < restEnergy m)
    (pt : 0 < θ) {z : Space} (b : energyAt θ z ≤ 200) :
    energyAt θ z / Collision.gamma (scaled m θ z) ∈
      Icc (0.99 * energyAt θ z) (energyAt θ z) := by
  have x : 0 ≤ energyAt θ z := by unfold energyAt; positivity
  rw [← scaled_energy pm pt z] at b
  have y := Collision.incident_ball h b
  have a := Collision.gamma_ge (scaled m θ z)
  have j : 0.99*Collision.gamma (scaled m θ z) ≤ 1 := by
    nlinarith only [Collision.gamma_sq (scaled m θ z),y,
      sq_nonneg (Collision.gamma (scaled m θ z)-1)]
  refine ⟨(le_div_iff₀ (zero_lt_one.trans_le a)).mpr ?_,div_le_self x a⟩
  linarith only [mul_le_mul_of_nonneg_left j x]

theorem incident_bounds (pt : 0 < θ) {p : Space × Space} (nz : kernel c θ p ≠ 0) :
    7.99 ≤ incidentU θ p ∧ incidentU θ p ≤ X θ p ∧ X θ p ≤ 400 := by
  have d : energyAt θ p.1 ≤ 200 := by
    by_contra! j
    exact nz (by rw [kernel,window_off _ j.le,zero_mul,zero_mul])
  have e : energyAt θ p.2 ≤ 200 := by
    by_contra! j
    exact nz (by rw [kernel,window_off _ j.le,mul_zero,zero_mul])
  obtain ⟨i,act,_,_,eq,_⟩ := kernel_active pt nz
  have l := partU (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1 pt d
  have r := partU (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.masses.2.1 pt e
  unfold incidentU X
  exact ⟨by linarith only [l.1,r.1,eq,i.lab_bounds.2.2.1,i.center.2.1,act.1],
    add_le_add l.2 r.2,eq ▸ i.lab_bounds.2.1⟩

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
