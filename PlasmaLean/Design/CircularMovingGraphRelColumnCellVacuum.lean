/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMeasured

/-! # Vacuum as a homogeneous comparison trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

open Pulse.Exterior

variable {T ρ e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r : Seed (charges e)}

/-- The empty cell solves every local shifted source law fixing the zero fiber. -/
theorem RadialPath.zero {G : ℝ → Cell → Cell} (h : ∀ t, G t 0 = 0) :
    RadialPath T ρ G 0 0 := by
  refine ⟨continuous_zero,fun _ => contDiff_const,fun _ => HasCompactSupport.zero,
    fun _ _ _ _ _ => rfl,fun _ _ => Lp.coeFn_zero ℝ 1 Species.μ,?_⟩
  intro t _
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
  rw [Pi.zero_apply,h,j,Pi.zero_apply,mul_zero,sub_zero]
  simp [dt]

theorem Realization.vacuum (a : Realization T e M P D Z L d par angle H l r) :
    a.Reference 0 0 := RadialPath.zero a.src.zero

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
