/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-!
# Weak normal flux in a thinning vacuum region

With zero perturbation flux at a conducting liner, Green's formula represents
a surface normal-flux test by the integral of the vacuum perturbation against
an extended test gradient. A fixed bounded gradient and uniformly bounded
magnetic energy make each flux test tend to zero as the gap volume shrinks.
-/
public section
noncomputable section
namespace PlasmaLean.Stability.VacuumGapFlux

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Cauchy–Schwarz against one in the finite-volume gap. -/
theorem gap_l1_bound (ν : Measure X) [IsFiniteMeasure ν] {B : X → E} (hB : MemLp B 2 ν) :
    (∫ x, ‖B x‖ ∂ν) ≤ Real.sqrt (∫ x, ‖B x‖ ^ 2 ∂ν) * Real.sqrt (ν.real univ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hp
    (Filter.Eventually.of_forall fun x => norm_nonneg (B x))
    (Filter.Eventually.of_forall fun _ : X => zero_le_one)
    (by simpa using hB.norm) (memLp_const (1 : ℝ))
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- Flux against a fixed surface test is at most its extension's gradient
bound times the square roots of vacuum energy and gap volume. -/
theorem normal_flux_bound [InnerProductSpace ℝ E] (ν : Measure X) [IsFiniteMeasure ν]
    {B grad : X → E}
    {flux G energy : ℝ} (hB : MemLp B 2 ν) (hint : Integrable (fun x => ⟪B x, grad x⟫) ν)
    (hgrad : ∀ᵐ x ∂ν, ‖grad x‖ ≤ G) (hG : 0 ≤ G)
    (henergy : (∫ x, ‖B x‖ ^ 2 ∂ν) ≤ energy)
    (hgreen : flux = ∫ x, ⟪B x, grad x⟫ ∂ν) :
    |flux| ≤ (G * Real.sqrt energy) * Real.sqrt (ν.real univ) := by
  rw [hgreen]
  have hB₁ := hB.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, G * ‖B x‖ ∂ν := by
      apply integral_mono_ae hint.abs (hB₁.norm.const_mul G)
      filter_upwards [hgrad] with x hx
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm G]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    _ ≤ G * (Real.sqrt energy * Real.sqrt (ν.real univ)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((gap_l1_bound ν hB).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))) hG
    _ = _ := by ring

/-- No uniform boundary derivative of the perturbation is needed in this weak limit. -/
theorem flux_tendsto_zero {ι : Type*} {l : Filter ι} {flux vol : ι → ℝ} {C : ℝ}
    (hvol : Tendsto vol l (𝓝 0)) (hbound : ∀ᶠ i in l, |flux i| ≤ C * Real.sqrt (vol i)) :
    Tendsto flux l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa using (tendsto_const_nhds (x := C)).mul (Real.continuous_sqrt.tendsto _ |>.comp hvol))
  simpa only [Real.norm_eq_abs] using hbound

end PlasmaLean.Stability.VacuumGapFlux
