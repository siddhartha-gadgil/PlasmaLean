/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldSupport

/-! # All three launch phases give the same far-field order -/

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


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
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


namespace FieldCost
variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

def power (g : Radials b₀ y L hi) :=
  (g.core.factor + g.shell.factor + g.vacuum.factor) * (cost x b₀.Rₘ 12 * b₀.D^2)

theorem power_nonneg (g : Radials b₀ y L hi) : 0 ≤ power g := by
  have a := g.core.factor_pos
  have b := g.shell.factor_pos
  have c := g.vacuum.factor_pos
  have d := cost_nonneg x b₀.Rₘ 12
  unfold power
  positivity

theorem far (sg : Sample.Singular L rate) (tr : Trace d.profile d.evolution U)
    (off : Clear v w Λ 13 b) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ‖localization b 1 (residual d t)‖^2 ≤ power g * (w/Λ)^2 := by
  let A := cost x b₀.Rₘ 12 * (b₀.D * (w/Λ))^2
  have n : 0 ≤ A := mul_nonneg (cost_nonneg ..) (sq_nonneg _)
  have o : power g * (w/Λ)^2 =
      (g.core.factor+g.shell.factor+g.vacuum.factor)*A := by unfold A power; ring
  have n₁ := g.core.factor_pos
  have n₂ := g.shell.factor_pos
  have n₃ := g.vacuum.factor_pos
  have y₀ := b₀.positive.2.2.2.1
  have use {V : ℝ → Cell} {Y : Pulse.Exterior.Profile}
      (q : Benchmark v (gate b₀ hi) b₀.P 10 L e Y V)
      (i : q.factor ≤ g.core.factor+g.shell.factor+g.vacuum.factor)
      (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • b))) :
      ‖localization b 1 (residual d t)‖^2 ≤ power g * (w/Λ)^2 := by
    rw [o]
    exact ((q.closed_unit d.profile d.evolution y₀ off e₀ b₀.box sg tr).2 t ht).trans
      (mul_le_mul_of_nonneg_right i n)
  by_cases i : Λ⁻¹ • b ∈ Mollifier.inside v
  · apply use g.core (by linarith)
    rw [radial_origin]
    simp [LaunchStress.step,i]
  by_cases j : Λ⁻¹ • b ∈ outsideRegion v
  · apply use g.shell (by linarith)
    rw [radial_origin,Stability.Peak.distribution_fixed x y]
    simp [LaunchStress.step,i,j]
  apply use g.vacuum (by linarith)
  ext p
  simp [value,distribution,LaunchStress.step,i,j]

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
