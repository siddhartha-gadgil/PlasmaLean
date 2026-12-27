/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSpatial

/-! # Convergence of the physical current on each cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {P : Parameters} {s : Sensors} {R : ℝ} {v : ℕ → Mild.Cell} {u : Mild.Cell}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- In finite dimension it suffices to test the dual space. -/
theorem vector_tendsto {f : ℕ → Y} {y : Y}
    (a : ∀ l : Y →L[ℝ] ℝ, Tendsto (fun n => l (f n)) atTop (𝓝 (l y))) :
    Tendsto f atTop (𝓝 y) := by
  let b := (Module.finBasis ℝ Y).equivFunL
  have t : Tendsto (fun n => b (f n)) atTop (𝓝 (b y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact a ((ContinuousLinearMap.proj i).comp b.toContinuousLinearMap)
  simpa only [Function.comp_def,b.symm_apply_apply] using
    (b.symm.continuous.tendsto (b y)).comp t

/-- A vector-valued continuous bounded momentum test passes to the
limit by testing its finitely many real coordinates. -/
theorem CellLimit.vector (h : CellLimit P s R v u)
    {W : Flight.Species.Momentum → Y} (c : Continuous W) {B : ℝ} (j : ∀ y, ‖W y‖ ≤ B) :
    Tendsto (fun n => ∫ y, v n y • W y ∂μ) atTop (𝓝 (∫ y, u y • W y ∂μ)) := by
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℝ _
  have i (w : Mild.Cell) : Integrable (fun y => w y • W y) μ :=
    (L1.integrable_coeFn w).smul_bdd B c.aestronglyMeasurable (ae_of_all _ j)
  apply vector_tendsto
  intro l
  have e (w : Mild.Cell) : l (∫ y, w y • W y ∂μ) = integralTest (fun y => l (W y)) w := by
    rw [← l.integral_comp_comm (i w),integralTest]
    simp only [map_smul,smul_eq_mul]
  simp_rw [e]
  exact h.whole (continuous_prod_of_discrete_left.mp (l.continuous.comp c))

/-- The true Maxwell electric current is one such finite-dimensional test. -/
theorem CellLimit.current (h : CellLimit P s R v u)
    (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) :
    Tendsto (fun n => ∫ y, v n y • Flight.Species.weight m q y ∂μ) atTop
      (𝓝 (∫ y, u y • Flight.Species.weight m q y ∂μ)) :=
  h.vector (Flight.Species.weight_cont m q pm) (Flight.Species.weight_norm m q pm)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
