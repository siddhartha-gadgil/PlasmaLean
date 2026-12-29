/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStatic

/-! # Uniform pointwise cap and support of the resolved Maxwell current -/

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

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground


theorem flow_cap (e : ℝ) (v : Cell) :
    ‖cellFlow masses (charges e) v‖ ≤ ‖v‖ * ‖charges e‖ := by
  rw [L1.norm_eq_integral_norm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn v).norm.mul_const _)
  filter_upwards with y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Species.weight_norm _ _ masses_pos _) (norm_nonneg _)

theorem source_cap (tr : Trace a m U) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ z ∂volume,
      ‖(-m.J t) z‖ ≤ cellCap (P.A+10*N) L * ‖charges e‖ ∧
      (z ∉ closedBall 0 (Λ*R+10) → (-m.J t) z = 0) := by
  filter_upwards [tr.slices,m.whole.current] with t b c
  filter_upwards [b,c,Lp.coeFn_neg (m.J t)] with z j k g
  change (m.J t) z = cellFlow masses (charges e) (stateAt L m.g t z) at k
  rw [g,Pi.neg_apply,k,← j,norm_neg,neg_eq_zero]
  refine ⟨(flow_cap e _).trans
    (mul_le_mul_of_nonneg_right (cellCap_le (tr.box _ _) (tr.support _ _)) (norm_nonneg _)),?_⟩
  intro n
  rw [tr.spatial _ _ n]
  exact norm_le_zero_iff.mp ((flow_cap e 0).trans (by simp))

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
