/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureElectrons

/-! # Coverage of the stopped sensors on the actual and comparison cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


theorem gate_zero (b : Calibrated) : rawGate b 0 = 0 := by
  have j : Real.smoothTransition ((rawCount 0 2-0.6)*(0.15:ℝ)⁻¹) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [raw_zero]; norm_num)
  unfold rawGate
  dsimp only
  rw [j,mul_zero,zero_mul,zero_mul]

include g in
theorem vacuum_covered :
    Operation.Covered b₀.P (gate b₀ hi) L (0:Cell) := by
  exact Stability.covered g.cfg ⟨by
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h
    rw [h]
    exact ⟨le_rfl,b₀.box⟩,by
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h _
    rw [h]
    exact ⟨le_rfl,b₀.compatible.2.2.2.2.1.le⟩,by
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h _
    exact h⟩

include g in
theorem Radials.sharp_covered (ht : t ∈ Icc 0 10) (Λ : ℝ) (z : Space) :
    Operation.Covered b₀.P (gate b₀ hi) L (sharpCells x y Λ t z) := by
  unfold sharpCells
  split
  · exact Stability.reference g.cfg g.shared.inner ht
  split
  · exact Stability.reference g.cfg g.shared.outer ht
  exact vacuum_covered g

include g in
theorem Radials.covered (tr : Trace d.profile d.evolution U) (t : ℝ) (z : Space) :
    Operation.Covered b₀.P (gate b₀ hi) L (U t z) :=
  Stability.covered g.cfg ⟨tr.box t z,tr.fuel t z,tr.support t z⟩

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
