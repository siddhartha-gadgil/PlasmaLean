/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSpecies
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionLaw

/-! # Signed conduction current as a sum of the six measured velocities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


theorem read_charge (v : Cell) (e : ℝ) (E : Space) :
    ⟪readE (Discrepancy.Exterior.cellFlow masses (charges e) v),E⟫ =
      ∑ i : Fin 6, charges e i * sample i (velocity (masses i) E) v := by
  have k := Discrepancy.Exterior.flow_int masses_pos (charges e) v
  have j := readE.integrable_comp k
  have read (u : Space) : readE (Species.electric u) = u := by
    ext i
    fin_cases i <;> rfl
  unfold Discrepancy.Exterior.cellFlow
  rw [← readE.integral_comp_comm k,real_inner_comm,← integral_inner j,integral_prod _ (j.const_inner E),
    integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [sample,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Species.weight,map_smul,read,real_inner_smul_right,real_inner_comm E,velocity]
  ring

theorem current_eq (q : Probe a B) (ka : HasCompactSupport a) (E : Space) (t : ℝ) :
    Conduction.current r (fun z => a z • E) t =
      ∑ i : Fin 6, charges (chargeUnit ε) i *
        moment i a (velocity (masses i) E) r.cells t := by
  simp only [moment,← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (velocity_integrable r q ka i E t).const_mul (charges (chargeUnit ε) i))]
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_right,Conduction.density,read_charge,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
