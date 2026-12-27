/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelCoordinates

/-! # Global step bounds on the actual cut Gaussian launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {c θ : ℝ}

/-- Product of the two individual incident acceptance factors. -/
def selection (θ : ℝ) (z : Space × Space) := window (energyAt θ z.1) * window (energyAt θ z.2)

/-- Both smooth acceptance factors lie between zero and one. -/
theorem selection_range (θ : ℝ) (z : Space × Space) : selection θ z ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (window_filter.range _).1 (window_filter.range _).1,
    (mul_le_of_le_one_right (window_filter.range _).1 (window_filter.range _).2).trans
      (window_filter.range _).2⟩

/-- The comparison can retain the incident factors on both sides at every point,
including points excluded by the launch windows. -/
theorem weighted_sandwich (hc : c ∈ Icc 52000 52002) (ht : 0 < θ) (z : Space × Space) :
    kernel c θ z ∈ Icc (selection θ z * step lower (E₀ θ z))
      (selection θ z * step upper (E₀ θ z)) := by
  change selection θ z * nuclear c (momenta θ z) ∈ _
  by_cases s : selection θ z = 0
  · simp only [s,zero_mul]
    exact ⟨le_rfl,le_rfl⟩
  have d : energyAt θ z.1 ≤ 200 := by
    by_contra! p
    exact s (by rw [selection,window_off _ p.le,zero_mul])
  have t : energyAt θ z.2 ≤ 200 := by
    by_contra! p
    exact s (by rw [selection,window_off _ p.le,mul_zero])
  obtain ⟨_,r,_,e⟩ := pair_eq c ht d t
  have y := channel_bounds hc (pair ht d t)
  rw [r] at y
  rw [e]
  have p := (selection_range θ z).1
  exact ⟨mul_le_mul_of_nonneg_left y.1 p,mul_le_mul_of_nonneg_left y.2 p⟩

/-- The majorant is valid everywhere and the minorant is valid through the
199 keV incident plateau. The comparison steps depend on Gaussian relative energy
alone even though the physical cross section uses true relative energy. -/
theorem sandwich (hc : c ∈ Icc 52000 52002) (ht : 0 < θ) (z : Space × Space) :
    0 ≤ kernel c θ z ∧ kernel c θ z ≤ step upper (E₀ θ z) ∧
    (energyAt θ z.1 ≤ 199 → energyAt θ z.2 ≤ 199 →
      step lower (E₀ θ z) ≤ kernel c θ z) := by
  obtain ⟨l,u⟩ := weighted_sandwich hc ht z
  obtain ⟨p,q⟩ := selection_range θ z
  obtain ⟨r,s⟩ := step_order (E₀ θ z)
  refine ⟨(mul_nonneg p r).trans l,u.trans (mul_le_of_le_one_left (r.trans s) q),?_⟩
  intro d t
  rwa [selection,window_filter.full _ d,window_filter.full _ t,one_mul,one_mul] at l

/-- The scalar upper-step peak controls the accepted law pointwise. -/
theorem kernel_bound (hc : c ∈ Icc 52000 52002) (ht : 0 < θ)
    (peak : ∀ j ∈ grid, upper j ≤ 16.9) (z : Space × Space) :
    kernel c θ z ∈ Icc (0:ℝ) 16.9 := by
  obtain ⟨p,u,_⟩ := sandwich hc ht z
  refine ⟨p,u.trans ?_⟩
  by_cases r : E₀ θ z ∈ Ico (8:ℝ) 82
  · obtain ⟨j,hj,b⟩ := panel_cover r
    rw [step_eq upper hj b]
    exact peak j hj
  · rw [step_off upper r]
    norm_num

/-- A vanishing reference energy always gives a vanishing kernel. -/
theorem coincident (hc : c ∈ Icc 52000 52002) (ht : 0 < θ) {z : Space × Space}
    (p : E₀ θ z = 0) : kernel c θ z = 0 := by
  obtain ⟨l,u,_⟩ := sandwich hc ht z
  rw [p,step_off upper (by norm_num : (0:ℝ) ∉ Ico 8 82)] at u
  exact le_antisymm u l

/-- There is a common calibrated cut Gaussian law on which all these pointwise
comparisons hold, uniformly in the physical coefficient. -/
theorem calibrated_sandwich :
    ∃ θ, ∃ hθ : θ ∈ Icc (15:ℝ) 15.01,
      PlasmaLean.Circular.Construction.Flow.Persist.Burn.Launch (law hθ) (capped θ) ∧
      ∀ c ∈ Icc (52000:ℝ) 52002, ∀ z,
        0 ≤ kernel c θ z ∧ kernel c θ z ≤ step upper (E₀ θ z) ∧
        (energyAt θ z.1 ≤ 199 → energyAt θ z.2 ≤ 199 →
          step lower (E₀ θ z) ≤ kernel c θ z) := by
  obtain ⟨θ,hθ,l⟩ := window_launch
  exact ⟨θ,hθ,l,fun _ hc => sandwich hc (by linarith only [hθ.1])⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
