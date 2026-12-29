/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralVacant

/-! # The input inventory contains no neutron population -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}


open Kinetic Kinetic.Joint


open Column Rel.Transfer MaxwellGroup Rel.Kernel.Local.Reaction

theorem neutron_zero {m : ℝ} (z : Zone d.a c m)
    {u : Mild.Cell} (same : Perturb.Same u ((inventory z).cell 0)) :
    rawCount u 5 = 0 := by
  have k : (initialLaw z 5).real univ = 0 := congrFun (initial_counts z) 5
  have j : Column.Measurements z ((inventory z).cell 0) 0 :=
    (inventory z).test (by norm_num : (0:ℝ) ∈ Icc 0 10)
  rw [same.count,j.number,species_zero,k,mul_zero]

theorem no_initial_neutron (s : FourTracks p.E r.system d.a.p P r.cells α) :
    ∀ᵐ z ∂volume, (s.nSystem.u 3).number 0 z = 0 := by
  have e := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at e
  filter_upwards [e] with z h
  rw [neutron_number s.neutralEq s.normalized]
  change (10:ℝ)^20 * rawCount (Operation.restore r.cells 0 z) 5 = 0
  by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core d.v.R d.v.z
  · rw [neutron_zero x (h.first i),mul_zero]
  by_cases o : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w
  · rw [neutron_zero y (h.second o i),mul_zero]
  rw [h.outside o,rawCount]
  have u : (∫ p, (0 : Mild.Cell) (5,p)) = 0 :=
    integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) 5)
  rw [u,mul_zero]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
