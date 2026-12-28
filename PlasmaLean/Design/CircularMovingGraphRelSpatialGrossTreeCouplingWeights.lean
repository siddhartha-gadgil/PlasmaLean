/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingChamber

/-! # Real integrals of the occupation and separate phase-source signs -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

variable {μ : Measure State} {g u : State → ℝ}

/-- Continuous tests are integrable on a finite law carried by a compact set. -/
theorem compact_int [IsFiniteMeasure μ] {K : Set State}
    (c : IsCompact K) (k : ∀ᵐ z ∂μ, z ∈ K) (f : Continuous u) : Integrable u μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem k]
  exact f.continuousOn.integrableOn_compact c

/-- Converting the positive part of a density inside an integral. -/
theorem weight_identity (m : Measurable g) :
    (Integrable u (weight μ g) ↔ Integrable (fun z => max (g z) 0 * u z) μ) ∧
    (∫ z, u z ∂weight μ g) = ∫ z, max (g z) 0 * u z ∂μ := by
  have e (x : ℝ) : (ENNReal.ofReal x).toReal = max x 0 := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,ENNReal.ofReal_of_nonpos h,ENNReal.toReal_zero]
    rw [max_eq_left h,ENNReal.toReal_ofReal h]
  rw [weight,integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [e,smul_eq_mul,iff_self,and_self]

/-- The source contribution is recovered exactly by subtracting the two
nonnegative weighted measures. -/
theorem signed_identity (m : Measurable g) (p : Integrable u (weight μ g))
    (q : Integrable u (weight μ (-g))) :
    Integrable (fun z => g z * u z) μ ∧
    (∫ z, u z ∂weight μ g) - (∫ z, u z ∂weight μ (-g)) = ∫ z, g z * u z ∂μ := by
  obtain ⟨h,e⟩ := weight_identity (μ:=μ) (u:=u) m
  obtain ⟨k,f⟩ := weight_identity (μ:=μ) (u:=u) m.neg
  have l (z : State) : max (g z) 0 * u z - max ((-g) z) 0 * u z = g z * u z := by
    rw [Pi.neg_apply]
    rcases le_total (g z) 0 with a|a
    · rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a)]
      ring
    rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a)]
    ring
  refine ⟨((h.mp p).sub (k.mp q)).congr (ae_of_all _ l),?_⟩
  rw [e,f,← integral_sub (h.mp p) (k.mp q)]
  exact integral_congr_ae (ae_of_all _ l)

/-- Integrability and equality of integrals for the physical occupancy. -/
theorem occupied_identity (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) (u : State → ℝ) :
    (Integrable u (occupied D y i r s) ↔
      Integrable (fun z => plasma y i z * u z) (box D y i r s)) ∧
    (∫ z, u z ∂occupied D y i r s) = ∫ z, plasma y i z * u z ∂box D y i r s := by
  have e : (fun z => max (plasma y i z) 0 * u z) =ᵐ[box D y i r s]
      (fun z => plasma y i z * u z) := by
    filter_upwards [plasma_nonneg d y i r s] with z h
    rw [max_eq_left h]
  obtain ⟨a,b⟩ := weight_identity (μ:=box D y i r s) (u:=u) (plasma_meas y i)
  exact ⟨a.trans (integrable_congr e),b.trans (integral_congr_ae e)⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
