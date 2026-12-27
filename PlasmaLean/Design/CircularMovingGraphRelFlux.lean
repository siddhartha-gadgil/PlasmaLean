/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLaunchPressure
public import PlasmaLean.Design.CircularMovingGraphRelFluxIntegrals


/-! # Incident and daughter powers on the same physical trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {q : ℝ} {u v : ℝ → Space → ℝ} {a : Space × Space → ℝ}
   (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

private theorem H_norm (θ : ℝ) (p : Space × Space) : ‖H θ p‖ ≤ 3900 := by
  rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 3560).trans (H_range θ p).1)]
  exact (H_range θ p).2

include hc ht d

theorem Y_upper {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) :
    spent (law ht) (law ht) q (kernel c θ) u v (H θ) t ≤ 3590*0.00652 := by
  obtain ⟨i,j,_⟩ := alpha_integrable hc ht
  have eq (p) : kernel c θ p * H θ p =
      kernel c θ p * ξ θ p + 3500 * kernel c θ p := by unfold ξ; ring
  have w : Integrable (fun p => kernel c θ p * H θ p) ((law ht).prod (law ht)) := by
    simp_rw [eq]
    exact j.add (i.const_mul _)
  refine (power_le d (H_measurable θ) (fun p _ => H_norm θ p) (fun p _ =>
    ⟨(by norm_num : (0:ℝ) ≤ 3560).trans (H_range θ p).1,le_rfl⟩) w h).trans ?_
  have p := (alpha_budget hc ht).1
  simp_rw [eq]
  rw [integral_add j (i.const_mul _),integral_const_mul]
  have b := (initial_intensity hc ht d).2
  simp only [eventRate,d.init₁,d.init₂,mul_one] at b
  linarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ q/4 by linarith [d.scale.1]),b]

theorem LU_upper {t : ℝ} (h : t ∈ Icc (0:ℝ) 10) :
    spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ) t ≤ 181/400 := by
  have b (p) (z : kernel c θ p ≠ 0) := incident_bounds (by linarith [ht.1] : 0 < θ) z
  have i : Integrable (fun p => kernel c θ p * X θ p) ((law ht).prod (law ht)) := by
    have m : Measurable (X θ) := by unfold X energyAt; fun_prop
    refine Integrable.of_bound (d.kernel.mul m).aestronglyMeasurable (16.9*400)
      (ae_of_all _ (fun p => ?_))
    by_cases z : kernel c θ p = 0
    · simp [z]; norm_num
    obtain ⟨l,w,k⟩ := b p z
    rw [norm_mul,Real.norm_of_nonneg (d.range p).1,Real.norm_of_nonneg (by linarith : 0 ≤ X θ p)]
    exact mul_le_mul (d.range p).2 k (by linarith) (by norm_num)
  refine (power_le d (incident_measurable θ) (B := 400) (fun p z => ?_)
    (fun p z => ⟨(by norm_num : (0:ℝ) ≤ 7.99).trans (b p z).1,(b p z).2.1⟩) i h).trans ?_
  · obtain ⟨l,w,k⟩ := b p z
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ incidentU θ p)]
    exact w.trans k
  have e := (cut hc ht).2.2
  linarith only [mul_le_mul_of_nonneg_left e.le (show 0 ≤ q/4 by linarith [d.scale.1]),d.scale.2]

/-- Event-weighted birth kinetic energy, birth pressure moment and incident
pressure removed, in keV per initial electron per second. The daughter
comparison is only required on the accepted channel. -/
theorem fluxes (ma : Measurable a)
    (ba : ∀ p, kernel c θ p ≠ 0 → a p ∈ Icc (3556/3560*H θ p) (H θ p)) :
    let R := eventRate (law ht) (law ht) q (kernel c θ) u v
    let F := spent (law ht) (law ht) q (kernel c θ) u v
    let Y := F (H θ)
    let YU := F a
    let LU := F (incidentU θ)
    ContinuousOn Y (Icc 0 10) ∧ ContinuousOn YU (Icc 0 10) ∧ ContinuousOn LU (Icc 0 10) ∧
    ∀ t ∈ Icc (0:ℝ) 10, Y t ≤ 3590*0.00652 ∧ 3556*R t ≤ YU t ∧ YU t ≤ Y t ∧
      7.99*R t ≤ LU t ∧ LU t ≤ 400*R t ∧ LU t ≤ 181/400 := by
  have ab (p) (z : kernel c θ p ≠ 0) : a p ∈ Icc (3556:ℝ) 3900 :=
    ⟨by linarith only [(ba p z).1,(H_range θ p).1],(ba p z).2.trans (H_range θ p).2⟩
  have an (p) (z : kernel c θ p ≠ 0) : ‖a p‖ ≤ 3900 := by
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 3556).trans (ab p z).1)]
    exact (ab p z).2
  have ub (p) (z : kernel c θ p ≠ 0) : incidentU θ p ∈ Icc (7.99:ℝ) 400 := by
    obtain ⟨l,r,s⟩ := incident_bounds (by linarith [ht.1] : 0 < θ) z
    exact ⟨l,r.trans s⟩
  have un (p) (z : kernel c θ p ≠ 0) : ‖incidentU θ p‖ ≤ 400 := by
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 7.99).trans (ub p z).1)]
    exact (ub p z).2
  refine ⟨d.continuous_spent (H_measurable θ) (H_norm θ),
    continuous_power d ma an (by norm_num),
    continuous_power d (incident_measurable θ) un (by norm_num),fun t h => ?_⟩
  have p := power_bounds d (incident_measurable θ) (by norm_num : (0:ℝ) ≤ 7.99) ub h
  refine ⟨Y_upper hc ht d h,(power_bounds d ma (by norm_num : (0:ℝ) ≤ 3556) ab h).1,
    ?_,p.1,p.2,LU_upper hc ht d h⟩
  refine mul_le_mul_of_nonneg_left (integral_mono (power_int d ma an h)
    (power_int d (H_measurable θ) (fun x _ => H_norm θ x) h) ?_)
    (by linarith [d.scale.1] : 0 ≤ q/4)
  intro x
  by_cases z : kernel c θ x = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right (ba x z).2 ((event_data d h).2 x)


/-- Actual angular birth law on any centered unit-direction probability. -/
theorem angular_fluxes {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {ω : Z → Space}
    (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0) :
    let R := eventRate (law ht) (law ht) q (kernel c θ) u v
    let F := spent (law ht) (law ht) q (kernel c θ) u v
    let Y := F (H θ)
    let YU := F (hαU θ ν ω)
    let LU := F (incidentU θ)
    ContinuousOn Y (Icc 0 10) ∧ ContinuousOn YU (Icc 0 10) ∧ ContinuousOn LU (Icc 0 10) ∧
    ∀ t ∈ Icc (0:ℝ) 10, Y t ≤ 3590*0.00652 ∧ 3556*R t ≤ YU t ∧ YU t ≤ Y t ∧
      7.99*R t ≤ LU t ∧ LU t ≤ 400*R t ∧ LU t ≤ 181/400 :=
  fluxes hc ht d (hαU_measurable θ ν m) (fun _ z =>
    hαU_bounds (by linarith [ht.1]) z m unit zero)

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
