/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerCoefficients

/-! # The matched density as a function of physical momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

open Flight.Species

variable {μ : Measure Space} {ι : Type} [Fintype ι]
    (F : Packet μ) (d : ℝ) {l : ℝ} (N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space)

def density (F : Packet μ) (d l N : ℝ) (a : Space) (c : ι → ℝ) (b : ι → Space)
    (p : Space) : ℝ :=
  let u := l⁻¹ • p
  d / l^3 * F.f u * shape N a c b u

theorem density_cont (l : ℝ) : Continuous (density F d l N a c b) := by
  have y := F.c
  have j := shape_cont c b N a
  unfold density
  fun_prop

theorem density_compact (h : 0 < l) : HasCompactSupport (density F d l N a c b) := by
  refine HasCompactSupport.intro
    (F.k.image (show Continuous (fun x : Space => l • x) by fun_prop)) ?_
  intro x e
  have i : F.f (l⁻¹ • x) = 0 := by
    by_contra n
    exact e ⟨_,subset_tsupport _ n,smul_inv_smul₀ h.ne' x⟩
  simp [density,i]

theorem density_nonneg (j : 0 ≤ d) (h : 0 < l)
    (p : ∀ u, F.f u ≠ 0 → 0 ≤ shape N a c b u) (x : Space) :
    0 ≤ density F d l N a c b x := by
  by_cases i : F.f (l⁻¹ • x) = 0
  · simp [density,i]
  exact mul_nonneg (mul_nonneg (div_nonneg j (pow_pos h 3).le) (F.p _)) (p _ i)

theorem density_test (h : 0 < l) {g : Space → ℝ} (m : Measurable g) :
    (∫ p, density F d l N a c b p * g p) =
      d * ∫ u, shape N a c b u * g (l • u) ∂μ := by
  have y : Measurable (fun u => shape N a c b u * g (l • u)) :=
    (shape_cont c b N a).measurable.mul (m.comp (by fun_prop : Measurable (fun u => l • u)))
  have z := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space)
    (fun u => F.f u * (shape N a c b u * g (l • u))) h.le
  simp only [smul_inv_smul₀ h.ne',smul_eq_mul,
    show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin] at z
  simp only [density,mul_assoc]
  rw [integral_const_mul,z,F.eval _ y]
  field_simp

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
