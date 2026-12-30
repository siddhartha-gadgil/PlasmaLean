/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPreparation

/-! # Radial readings for a current-carrying packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup


variable {ι : Type} [Fintype ι] {l : ℝ}

/-- A radial observable sees only the scalar part of the angular shape,
even when dipole and quadrupole corrections are both present. -/
theorem radial_test (z : Matched.Seed) (d N : ℝ) (a : Space)
    (c : ι → ℝ) (b : ι → Space) (hl : 0 < l) {k : Space → ℝ}
    (ck : Continuous k) (rk : ∀ u v : Space, ‖u‖ = ‖v‖ → k u = k v) :
    (∫ p, Layer.density z.packet d l N a c b p * k p) =
      d * (N * ∫ u, k (l • u) ∂z.law) := by
  let := z.prob
  have j : Radial z.law (fun u => k (l • u)) := by
    refine ⟨z.spherical,z.radial.bounded,by fun_prop,?_⟩
    intro e u
    apply rk
    rw [norm_smul,norm_smul,e.norm_map]
  rw [Layer.density_test z.packet d N a c b hl ck.measurable,← j.shape_mean c b N a]
  apply congrArg (d * ·)
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem cooler {m : ℝ} (hl : l ∈ Ioc (0:ℝ) 1) (u : Space) :
    shellK m (l • u) ≤ shellK m u := by
  have k : ‖l • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_of_nonneg hl.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hl.2
  unfold shellK
  gcongr

theorem energy_le (z : Matched.Seed) {d N : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N)
    (a : Space) (c : ι → ℝ) (b : ι → Space) (hl : l ∈ Ioc (0:ℝ) 1) :
    (∫ p, Layer.density z.packet d l N a c b p * shellK z.mass p) ≤
      d * (N * ∫ u, shellK z.mass u ∂z.law) := by
  let := z.prob
  have g : Continuous (shellK z.mass) := by unfold shellK; fun_prop
  have j (u v : Space) (e : ‖u‖ = ‖v‖) : shellK z.mass u = shellK z.mass v := by
    simp only [shellK,e]
  rw [radial_test z d N a c b hl.1 g j]
  apply mul_le_mul_of_nonneg_left _ hd
  apply mul_le_mul_of_nonneg_left _ hN
  exact integral_mono (z.radial.integrable (by fun_prop)) (z.radial.integrable g) (cooler hl)

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
