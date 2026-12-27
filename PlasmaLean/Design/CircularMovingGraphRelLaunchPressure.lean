/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunchDirections
public import PlasmaLean.Design.CircularMovingGraphRelThermal

/-! # Relativistic pressure moment at alpha birth -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Pressure moment of the outgoing alpha at a specified direction. -/
def alphaU (θ : ℝ) (p : Space × Space) (v : Space) :=
  let k := alphaEnergy θ p v
  k*(1-k/(2*(Collision.A+k)))

/-- Conditional pressure moment for the direction distribution of the product. -/
def hαU {Y : Type*} [MeasurableSpace Y] (θ : ℝ) (ν : Measure Y)
    (ω : Y → Space) (p : Space × Space) := ∫ y, alphaU θ p (ω y) ∂ν

/-- Joint measurability in both incident draws and the outgoing direction. -/
theorem alphaU_measurable (θ : ℝ) : Measurable (Function.uncurry (alphaU θ)) := by
  let k := Function.uncurry (alphaEnergy θ)
  have m : Measurable k := alphaEnergy_measurable θ
  change Measurable (fun z => k z*(1-k z/(2*(Collision.A+k z))))
  fun_prop

variable {θ c : ℝ} {p : Space × Space} {v : Space}

/-- The alpha pressure formula gives the mass-shell pressure observable, with
an explicit bound on the kinetic deficit over the entire birth interval. -/
theorem pressure_birth {k : ℝ} (h : k ∈ Ioo (1700:ℝ) 6100) :
    k*(1-k/(2*(Collision.A+k))) = pressureAt Collision.A k ∧
    k*(1-k/(2*(Collision.A+k))) ∈ Icc ((3556/3560)*k) k := by
  have a := Collision.masses.2.2.2.1.1
  have b : 0 < k := by linarith only [h.1]
  have d : 0 < 2*(Collision.A+k) := by linarith only [a,b]
  have r : k/(2*(Collision.A+k)) ≤ 4/3560 := by
    apply (div_le_iff₀ d).mpr
    linarith only [h.2,a]
  have q : 0 < Collision.A := by linarith only [a]
  constructor
  · unfold pressureAt
    field_simp
    ring
  · constructor
    · rw [mul_comm _ k]
      exact mul_le_mul_of_nonneg_left (by linarith only [r]) b.le
    · exact mul_le_of_le_one_right b.le (sub_le_self _ (div_nonneg b.le d.le))

/-- Energy and pressure are bounded on every accepted incident pair and
every unit direction. In particular the pressure factor applies before averaging. -/
theorem alphaU_bounds (pt : 0 < θ) (nz : kernel c θ p ≠ 0) (hv : ‖v‖ = 1) :
    alphaEnergy θ p v ∈ Ioo (1700:ℝ) 6100 ∧
    alphaU θ p v = pressureAt Collision.A (alphaEnergy θ p v) ∧
    alphaU θ p v ∈ Icc ((3556/3560)*alphaEnergy θ p v) (alphaEnergy θ p v) := by
  obtain ⟨i,a,_,_,t⟩ := alpha_birth pt nz
  have b : alphaEnergy θ p v ∈ Ioo (1700:ℝ) 6100 := by
    rw [t]
    exact i.alpha_window a hv
  exact ⟨b,pressure_birth b⟩

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {ω : Y → Space}

/-- The conditional pressure moment is measurable on the entire pair space. -/
theorem hαU_measurable (θ : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (m : Measurable ω) :
    Measurable (hαU θ ν ω) := by
  have q : Measurable (fun z : (Space × Space) × Y => (z.1,ω z.2)) :=
    measurable_fst.prodMk (m.comp measurable_snd)
  have h := (alphaU_measurable θ).comp q
  unfold hαU
  exact (h.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- Integrability of both birth observations under every unit direction law. -/
theorem direction_int (pt : 0 < θ) (nz : kernel c θ p ≠ 0)
    (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) :
    Integrable (fun y => alphaEnergy θ p (ω y)) ν ∧
    Integrable (fun y => alphaU θ p (ω y)) ν := by
  have e := (alphaEnergy_measurable θ).of_uncurry_left (x := p)
  have u := (alphaU_measurable θ).of_uncurry_left (x := p)
  refine ⟨Integrable.of_bound (e.comp m).aestronglyMeasurable 6100 ?_,
    Integrable.of_bound (u.comp m).aestronglyMeasurable 6100 ?_⟩
  · filter_upwards [unit] with y hy
    obtain ⟨l,r⟩ := (alphaU_bounds pt nz hy).1
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [l])]
    exact r.le
  · filter_upwards [unit] with y hy
    obtain ⟨⟨l,r⟩,_,a,b⟩ := alphaU_bounds pt nz hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [a,l])]
    exact b.trans r.le

/-- The alpha birth pressure is within the required fraction of its mean
lab kinetic energy. No isotropy beyond zero first angular moment is used. -/
theorem hαU_bounds (pt : 0 < θ) (nz : kernel c θ p ≠ 0)
    (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0) :
    hαU θ ν ω p ∈ Icc ((3556/3560)*H θ p) (H θ p) := by
  have j : Integrable ω ν := .of_bound m.aestronglyMeasurable 1 (unit.mono fun _ h => h.le)
  obtain ⟨i,u⟩ := direction_int pt nz m unit
  rw [← directional_mean pt nz j unit zero,hαU,← integral_const_mul]
  exact ⟨integral_mono_ae (i.const_mul _) u
    (unit.mono fun _ hy => (alphaU_bounds pt nz hy).2.2.1),
    integral_mono_ae u i (unit.mono fun _ hy => (alphaU_bounds pt nz hy).2.2.2)⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
