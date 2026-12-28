/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowPhysical
public import PlasmaLean.Design.CircularMovingGraphRelAxialCentered

/-! # Signed SI charge and its physical current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


theorem signed_source (e : ℝ) : SourceFree (charges e) := by
  intro b P M L u p
  have i := ((Operation.cover p).test b (φ:=fun y => charges e y.1)
    (fun i => continuous_const (y:=charges e i))).1
  obtain ⟨d,t,e₀,a,h,_⟩ := Operation.counts b p
  rw [integral_prod _ i,integral_count]
  simp only [integral_mul_const,Fin.sum_univ_succ]
  norm_num [charges,d,t,e₀,a,h]
  ring

theorem neutral_moment {N : ℝ} (z : Rel.Kernel.Zone a c N) (ht : t ∈ Icc 0 10) :
    countMoment (charges 1) ((Column.inventory z).cell t) = 0 := by
  have j : Column.Measurements z ((Column.inventory z).cell t) t := (Column.inventory z).test ht
  obtain ⟨k,l⟩ := j.nuclei ht
  rw [moment_eq]
  norm_num [Fin.sum_univ_succ,charges,j.electron ht]
  linarith only [k,l]

def chargeFactor : ℝ := 10^20 * 1.602176634e-19

theorem chargeFactor_pos : 0 < chargeFactor := by unfold chargeFactor; norm_num

/-- Net charge per cubic metre in the physical phase distribution. -/
def netSI (t : ℝ) (z : Space) := chargeFactor * countMoment (charges 1) (r.phase t z)

theorem density_motion (t : ℝ) (z : Space) :
    densitySI r t z = carrierSI • motion (charges 1) (r.phase t z) := by
  have q (i : Fin 6) : charges 1.602176634e-19 i = (1.602176634e-19:ℝ) * charges 1 i := by
    fin_cases i <;> norm_num [charges]
  rw [densitySI,motion,Discrepancy.Exterior.cellFlow,
    ← readE.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _),← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul,read_weight,q,smul_smul,smul_smul,smul_smul]
  congr 1
  unfold MeteredRun.phase carrierSI Operation.restore
  ring

theorem net_bound (t : ℝ) (z : Space) :
    ‖netSI r t z‖ ≤ chargeFactor * carriers (r.phase t z) := by
  rw [netSI,norm_mul,Real.norm_of_nonneg chargeFactor_pos.le]
  apply mul_le_mul_of_nonneg_left _ chargeFactor_pos.le
  refine norm_integral_le_of_norm_le (carrier_int (r.phase t z)) ?_
  filter_upwards [r.traces.box t (Spatial.back z)] with p hp
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ r.phase t z p from hp.1),Real.norm_eq_abs]
  exact le_rfl

theorem net_integrable (t : ℝ) : Integrable (netSI r t) := by
  have m : StronglyMeasurable (r.phase t) :=
    r.traces.meas.comp_measurable (show Measurable (fun z => (t,Spatial.back z))
      by unfold Spatial.back; fun_prop)
  have n := (moment_cont (charges 1)).comp_stronglyMeasurable m
  exact ((carriers_integrable r t).const_mul _).mono'
    (stronglyMeasurable_const.mul n).aestronglyMeasurable (Eventually.of_forall (net_bound r t))

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
