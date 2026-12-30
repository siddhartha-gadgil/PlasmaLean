/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldPacked

/-! # Global order-area control of Maxwell increments in both moments -/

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


/-- The increment is measured at the same spatial point and with respect to
the actual convolved winding data. The stationary background cancels. -/
structure FieldTotal (Y Z : MaxwellGroup.State) (B : ℝ) : Prop where
  first : Integrable (fun z => ‖Y z - Z z‖)
  second : Integrable (fun z => ‖Y z - Z z‖^2)
  sum : (∫ z, ‖Y z - Z z‖) + (∫ z, ‖Y z - Z z‖^2) ≤ B

theorem FieldTotal.bounds {Y Z : MaxwellGroup.State}
    (h : FieldTotal Y Z B) :
    (∫ z, ‖Y z - Z z‖) ≤ B ∧ (∫ z, ‖Y z - Z z‖^2) ≤ B :=
  ⟨(le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans h.sum,
    (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans h.sum⟩

namespace FieldCost

theorem total {Y Z : MaxwellGroup.State} {R : ℝ}
    (off : ∀ᵐ z ∂volume, z ∉ closedBall 0 R → (Y-Z) z = 0)
    (u : (∫ x, mix (Y-Z) x) ≤ B) : FieldTotal Y Z B := by
  have e := Lp.coeFn_sub Y Z
  have f : Integrable (fun z => ‖(Y-Z) z‖) := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have i := ((Lp.memLp (Y-Z)).restrict (closedBall (0:Space) R)).norm.integrable (by norm_num)
    have h : (closedBall (0:Space) R).indicator (fun z => ‖(Y-Z) z‖) =ᵐ[volume]
        fun z => ‖(Y-Z) z‖ := by
      filter_upwards [off] with z j
      by_cases k : z ∈ closedBall (0:Space) R
      · exact indicator_of_mem k _
      rw [indicator_of_notMem k,j k,norm_zero]
    exact ((integrable_indicator_iff measurableSet_closedBall).mpr i).congr h
  have s := integrable_sq (Y-Z)
  have n : (fun z => ‖(Y-Z) z‖) =ᵐ[volume] fun z => ‖Y z-Z z‖ :=
    e.mono fun _ h => congrArg norm h
  have q : (fun z => ‖(Y-Z) z‖^2) =ᵐ[volume] fun z => ‖Y z-Z z‖^2 :=
    n.mono fun _ h => congrArg (·^2) h
  refine ⟨f.congr n,s.congr q,?_⟩
  rw [← integral_congr_ae n,← integral_congr_ae q,← integral_add f s]
  exact u

end FieldCost

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
