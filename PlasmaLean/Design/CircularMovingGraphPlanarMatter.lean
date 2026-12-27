/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarMass

/-! # Charged matter measure at a localized six-species momentum cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open Metric
open scoped ENNReal
namespace Kinetic

/-- Only species 5, the neutron, is omitted from the charged energy.
The density agrees with the actual cell on its nonnegative cone. -/
def chargedDensity (u : Cell) (y : Species.Momentum) : NNReal :=
  if y.1 = 5 then 0 else (u y).toNNReal

theorem density_meas (u : Cell) : Measurable (chargedDensity u) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_const (Lp.stronglyMeasurable u).measurable.real_toNNReal

def chargedLaw (u : Cell) : Measure Species.Momentum :=
  Species.μ.withDensity (fun y => ↑(chargedDensity u y))

theorem density_bound (u : Cell) (y : Species.Momentum) :
    (chargedDensity u y : ℝ) ≤ ‖u y‖ := by
  unfold chargedDensity
  split
  · exact norm_nonneg _
  rw [Real.coe_toNNReal',Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem cell_support (R : ℝ) (f : Fin 6 → Space → ℝ) :
    ∀ᵐ y ∂Species.μ, y ∉ allSlots R → cellOf R f y = 0 := by
  unfold cellOf
  split
  · rename_i h
    filter_upwards [h.coeFn_toL1] with y a b
    rw [a,crop,indicator_of_notMem b]
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y a _
  exact a

theorem law_integrable {g : Species.Momentum → ℝ}
    (R : ℝ) (f : Fin 6 → Space → ℝ) (c : Continuous g) :
    Integrable g (chargedLaw (cellOf R f)) := by
  have cp : IsCompact (allSlots R) := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨M,d⟩ := cp.exists_bound_of_continuousOn c.continuousOn
  let u := cellOf R f
  apply (integrable_withDensity_iff_integrable_smul (density_meas u)).mpr
  refine ((L1.integrable_coeFn u).norm.mul_const |M|).mono'
    ((density_meas u).aestronglyMeasurable.smul c.aestronglyMeasurable) ?_
  filter_upwards [cell_support R f] with y a
  by_cases h : y ∈ allSlots R
  · rw [NNReal.smul_def,norm_smul,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact mul_le_mul (density_bound u y) ((d y h).trans (le_abs_self M))
      (norm_nonneg _) (norm_nonneg _)
  have e : u y = 0 := a h
  simp [chargedDensity,e]

def plasma (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (E B : ℝ × ℝ → Space) :
    Sources Species.Momentum where
  v := velocity
  q := fun y => charges e y.1
  K := cost
  m := fun z => chargedLaw (cellsOf L g z)
  E := E
  B := B

theorem dispersion (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (E B : ℝ × ℝ → Space) :
    (plasma e L g E B).Dispersion ‖charges e‖ := by
  refine ⟨fun y => Pulse.Retarded.sublight (masses_pos y.1) y.2,
    kinetic_rate e,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · exact law_integrable L (fun i => g i z) (continuous_const.add cost_cont)
  · exact law_integrable L (fun i => g i z)
      (((PiLp.continuous_apply 2 _ 2).comp velocity_cont).mul (continuous_const.add cost_cont))
  · exact law_integrable L (fun i => g i z)
      ((continuous_of_discreteTopology (f := charges e)).comp continuous_fst)

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
