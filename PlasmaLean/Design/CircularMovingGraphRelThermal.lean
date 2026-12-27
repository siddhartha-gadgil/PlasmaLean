/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEvent

/-! # Physical velocity and pressure diagnostics for bounded energy profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

/-- In units with light speed one, this is half the momentum-velocity product
on the mass shell with rest energy m and kinetic energy k. -/
def pressureAt (m k : ℝ) : ℝ := k*(2*m+k)/(2*(m+k))

/-- Half the rest mass times squared physical velocity, in the same units. -/
def velocityAt (m k : ℝ) : ℝ := m*(k*(2*m+k))/(2*(m+k)^2)

/-- The mass shell gives the momentum formulas for both observations. -/
theorem mass_shell {m k p2 : ℝ} (e : (m+k)^2 = m^2+p2) :
    pressureAt m k = p2/(2*(m+k)) ∧ velocityAt m k = m*p2/(2*(m+k)^2) := by
  have q : k*(2*m+k) = p2 := by linarith only [e]
  rw [pressureAt,velocityAt,q]
  exact ⟨rfl,rfl⟩

/-- Exact deficits in using a pressure moment for energy and a velocity moment
for pressure. Both corrections vanish at rest. -/
theorem deficits {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) :
    k - pressureAt m k = k^2/(2*(m+k)) ∧
    pressureAt m k - velocityAt m k = pressureAt m k*(k/(m+k)) := by
  have p := add_pos_of_pos_of_nonneg hm hk
  unfold pressureAt velocityAt
  constructor <;> field_simp <;> ring

/-- The kinetic moment and the pressure moment strictly differ at positive energy. -/
theorem pressure_deficit {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    velocityAt m k < pressureAt m k ∧ pressureAt m k < k := by
  obtain ⟨x,y⟩ := deficits hm hk.le
  constructor
  · rw [← sub_pos,y]
    unfold pressureAt
    positivity
  · rw [← sub_pos,x]
    positivity

/-- Sharp relative deficit estimate with independently bounded mass and energy. -/
theorem velocity_bounds {m k m₀ cap : ℝ} (hp : 0 < m₀) (hm : m₀ ≤ m)
    (hk : k ∈ Icc 0 cap) :
    0 ≤ velocityAt m k ∧ velocityAt m k ≤ pressureAt m k ∧ pressureAt m k ≤ k ∧
    pressureAt m k - velocityAt m k ≤ pressureAt m k * (cap/(m₀+cap)) := by
  have p := hp.trans_le hm
  have q := hk.1
  have d := q.trans hk.2
  have u : 0 ≤ pressureAt m k := by unfold pressureAt; positivity
  obtain ⟨x,y⟩ := deficits p q
  refine ⟨by unfold velocityAt; positivity,sub_nonneg.mp ?_,sub_nonneg.mp ?_,?_⟩
  · rw [y]
    positivity
  · rw [x]
    positivity
  · rw [y]
    apply mul_le_mul_of_nonneg_left _ u
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul hk.2 hm hp.le d]

/-- Observable consequences of a bounded mass and energy support. The last two
parameters are the integrated pressure moment and physical velocity moment. -/
structure Observation (m₀ cap u v : ℝ) : Prop where
  nonneg : 0 ≤ v
  upper : v ≤ u
  deficit : u-v ≤ u * (cap/(m₀+cap))

/-- Integrate the support estimate. A variable mass allows the thermal ions to be
treated together. The measure can include all their particle weights. -/
theorem Observation.of_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {m k : X → ℝ} {m₀ cap : ℝ}
    (mm : Measurable m) (mk : Measurable k) (hp : 0 < m₀)
    (bounds : ∀ᵐ x ∂μ, m₀ ≤ m x ∧ k x ∈ Icc 0 cap) :
    Observation m₀ cap (∫ x, pressureAt (m x) (k x) ∂μ) (∫ x, velocityAt (m x) (k x) ∂μ) := by
  have q := bounds.mono fun _ h => velocity_bounds hp h.1 h.2
  have i : Integrable (fun x => pressureAt (m x) (k x)) μ := by
    apply (integrable_const cap).mono'
    · apply Measurable.aestronglyMeasurable
      unfold pressureAt
      fun_prop
    · filter_upwards [bounds,q] with x hx v
      rw [Real.norm_of_nonneg (v.1.trans v.2.1)]
      exact v.2.2.1.trans hx.2.2
  have j : Integrable (fun x => velocityAt (m x) (k x)) μ := by
    apply i.mono'
    · apply Measurable.aestronglyMeasurable
      unfold velocityAt
      fun_prop
    · filter_upwards [q] with x v
      rw [Real.norm_of_nonneg v.1]
      exact v.2.1
  refine ⟨integral_nonneg_of_ae (q.mono fun _ v => v.1),
    integral_mono_ae j i (q.mono fun _ v => v.2.1),?_⟩
  rw [← integral_sub i j,← integral_mul_const]
  exact integral_mono_ae (i.sub j) (i.mul_const _) (q.mono fun _ v => v.2.2.2)

/-- Central masses meet the lower bounds needed for both electron and thermal
ion observations. -/
theorem mass_bounds : 510 < restEnergy Bosch.electron ∧ restEnergy Bosch.electron < 511 ∧
    1875000 < restEnergy Bosch.D ∧ 1875000 < restEnergy Bosch.Tm ∧
    1875000 < restEnergy Bosch.A := by
  norm_num [restEnergy,Bosch.electron,Bosch.D,Bosch.Tm,Bosch.A]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
