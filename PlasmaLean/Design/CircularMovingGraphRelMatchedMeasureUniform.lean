/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureGlobal

/-! # A single kinetic comparison constant before width, scale and angular rates -/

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


theorem Compared.mono (h : Compared U x y Λ C) (e : C ≤ K) : Compared U x y Λ K :=
  fun t ht => ⟨(h t ht).1,(h t ht).2.trans e⟩

theorem Radials.uniform (g : Radials b₀ y L hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → ∀ᶠ Λ : ℝ in atTop,
      ∀ {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
        (d : BalancedPulse b₀ W S₀ w Λ L F hi rate), Sample.Singular L rate →
        ∀ U, Trace d.profile d.evolution U → Compared U x y Λ (C*(w+13)*Λ^2) := by
  obtain ⟨B,p,h⟩ := propagated_volume v
  refine ⟨g.coefficient B+1,add_pos_of_nonneg_of_pos (g.coefficient_nonneg p.le) zero_lt_one,?_⟩
  intro w pw
  filter_upwards [h w pw,eventually_ge_atTop (1:ℝ)] with Λ band l
  intro W S₀ rate d sg U tr
  exact (g.compared d sg tr l band).mono (by
    gcongr
    exact le_add_of_nonneg_right zero_le_one)

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
