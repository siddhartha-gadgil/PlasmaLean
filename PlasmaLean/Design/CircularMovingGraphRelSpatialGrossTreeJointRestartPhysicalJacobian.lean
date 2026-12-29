/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhysicalMassing

/-! # Physical volume, time and density transformations -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Dilated

variable {z₀ : Book} {μ₀ : Measure Book} {ℓ : ℝ}

variable {ξ : ℝ → ℝ} {φ ψ : Space → ℝ}


theorem density_map {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} {w : A → ℝ} {g : B → ℝ} (m : Measurable f)
    (l : Measurable g) (e : ∀ x, g (f x) = w x) :
    (μ.withDensity (fun x => ENNReal.ofReal (w x))).map f =
      (μ.map f).withDensity (fun z => ENNReal.ofReal (g z)) := by
  ext V b
  rw [Measure.map_apply m b,withDensity_apply _ (m b),withDensity_apply _ b,
    setLIntegral_map b l.ennreal_ofReal m]
  simp_rw [e]

theorem density_push {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {w : A → ℝ} {g : B → ℝ}
    {c j : ℝ} (m : Measurable f) (l : Measurable g) (e : ∀ x, g (f x) = w x)
    (hc : 0 ≤ c) (hj : 0 ≤ j) (v : μ.map f = ENNReal.ofReal j • ν) :
    c.toNNReal • (μ.withDensity (fun x => ENNReal.ofReal (w x))).map f =
      ν.withDensity (fun z => ENNReal.ofReal ((c*j) * g z)) := by
  rw [density_map μ m l e,v,withDensity_smul_measure,← Measure.coe_nnreal_smul,
    smul_smul]
  change (ENNReal.ofReal c * ENNReal.ofReal j) • _ = _
  rw [← ENNReal.ofReal_mul hc,← withDensity_smul _ l.ennreal_ofReal]
  simp_rw [ENNReal.ofReal_mul (mul_nonneg hc hj)]
  rfl

theorem spatial_map (p : 0 < κ) (D : Set Space) :
    (volume.restrict D).map (fun x : Space => κ • x) =
      ENNReal.ofReal (κ^3)⁻¹ • volume.restrict (Dilute.region κ D) := by
  have e : MeasurableEmbedding (fun x : Space => κ • x) :=
    (Homeomorph.smulOfNeZero κ p.ne' : Space ≃ₜ Space).measurableEmbedding
  have m := e.restrict_map volume (Dilute.region κ D)
  have v : (fun x : Space => κ • x) ⁻¹' Dilute.region κ D = D := by
    ext x
    change κ⁻¹ • κ • x ∈ D ↔ x ∈ D
    rw [inv_smul_smul₀ p.ne']
  rw [v,Measure.map_addHaar_smul _ p.ne',
    show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,
    abs_of_pos (by positivity : 0 < (κ^3)⁻¹),Measure.restrict_smul] at m
  exact m.symm

theorem temporal_map (p : 0 < κ) :
    (volume.restrict (Ioc (0:ℝ) 10)).map (fun t => κ*t) =
      ENNReal.ofReal κ⁻¹ • volume.restrict (Ioc 0 (κ*10)) := by
  have e : MeasurableEmbedding (fun x : ℝ => κ*x) :=
    (Homeomorph.smulOfNeZero κ p.ne' : ℝ ≃ₜ ℝ).measurableEmbedding
  have m := e.restrict_map volume (Ioc 0 (κ*10))
  have v : (fun t : ℝ => κ*t) ⁻¹' Ioc 0 (κ*10) = Ioc 0 10 := by
    ext x
    exact and_congr (mul_pos_iff_of_pos_left p) (mul_le_mul_iff_right₀ p)
  rw [v] at m
  have l := Measure.map_addHaar_smul (volume : Measure ℝ) p.ne'
  simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr p),smul_eq_mul] at l
  rw [l,Measure.restrict_smul] at m
  exact m.symm

end Dilated
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
