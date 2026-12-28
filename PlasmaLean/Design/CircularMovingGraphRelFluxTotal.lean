/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxVolume

/-! # The two funded radiation balances on a measured volume -/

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
open scoped ContDiff ENNReal


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

variable {a : Preparation} {c N t : ℝ} (x : Zone a c N)
    {D : Set Space} {S : ℝ → ℝ} {R L : ℝ}

open PhotonCost

/-- Integrated in physical position. For the core with initial electron
density 10^20 m⁻³ the final conversion to joules is 10^20 times one keV.
The volumetric material and free–free terms are homogeneous. -/
def totalEnergy (D : Set Space) (b t : ℝ) :=
  volume.real D * (material x t + (∫ s in (0:ℝ)..t, x.control.B s)) +
    (∫ z in D, m.mean b t z) + m.outward D b 0 t +
    (∫ z in D, ∫ s in (0:ℝ)..t, x.control.C s - m.loss b s z)

theorem residual (r : Regime m S R L) (bd : Bornology.IsBounded D) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z in D, ∫ s in (0:ℝ)..t, x.control.C s - m.loss (S 0) s z) =
    volume.real D * (∫ s in (0:ℝ)..t, x.control.C s) -
      (∫ z in D, ∫ s in (0:ℝ)..t, m.loss (S 0) s z) := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 10 := Icc_subset_Icc_right ht.2
  have i := (x.control.continuous_C.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  have j (z) := ((r.loss_cont z).mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  simp_rw [intervalIntegral.integral_sub i (j _)]
  rw [integral_sub (integrableOn_const bd.measure_lt_top.ne) (m.spent_integrable bd _ ht.1),
    setIntegral_const,smul_eq_mul]

theorem volume_combined (r : Regime m S R L) (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (ht : t ∈ Icc (0:ℝ) 10) :
    m.totalEnergy x D (S 0) t + volume.real D * (50 - x.thermal 0) =
      volume.real D * (50 + S 0 + Rel.Q*x.s.burn t) ∧
    m.totalEnergy x D (S 0) t + volume.real D * reduced x (S 0) =
      volume.real D * (50 + Rel.Q*x.s.burn t) := by
  have eq : m.totalEnergy x D (S 0) t = volume.real D * (material x t + channels x (S 0) t) := by
    unfold totalEnergy channels
    rw [m.residual x r bd ht,add_assoc _ (∫ z in D, m.mean (S 0) t z),
      m.volume_prefix md bd _ ht.1]
    ring
  obtain ⟨l,h⟩ := prefix_balance x ht (S 0)
  rw [eq,← mul_add,← mul_add,h,l]
  exact ⟨rfl,rfl⟩

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
