/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldUniform

/-! # A common area estimate on the kinetic and electromagnetic histories -/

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


theorem Radials.joint (g : Radials b₀ y L hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop,
      ∀ {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        (d : BalancedPulse b₀ W S₀ w Λ L F hi rate), Sample.Singular L rate →
        ∀ U, Trace d.profile d.evolution U →
          Compared U x y Λ (C*(w+14)*Λ^2) ∧ FieldsCompared d (C*(w+14)*Λ^2) := by
  obtain ⟨A,pa,h⟩ := g.uniform
  obtain ⟨B,pb,k⟩ := g.field_uniform
  refine ⟨A+B,add_pos pa pb,?_⟩
  intro w pw
  filter_upwards [h w pw,k w pw] with Λ i j
  intro W S₀ rate d sg U tr
  exact ⟨(i d sg U tr).mono (by gcongr <;> linarith),
    (j d sg U tr).mono (by gcongr; linarith)⟩

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
