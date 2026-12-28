/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxDirectional

/-! # Angular averaging of the energy flux -/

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

def drift (b u t : ℝ) (z v : Space) :=
  deriv (fun h : ℝ => m.fluence b u t (z+h • v) v) 0

/-- Divergence of accumulated flux in the sense of the angular
integral of the directional derivatives. -/
def exportDensity (b u t : ℝ) (z : Space) := ∫ n, m.drift b u t z (velocity n) ∂isotropic

theorem drift_eq (b u t : ℝ) (z v : Space) :
    m.drift b u t z v =
      (∫ s in u..t, m.exchange b s z v) + (m.intensity b u z v-m.intensity b t z v) :=
  (m.directional b u t z v).deriv

theorem exchange_integrable (b u t : ℝ) (z : Space) :
    Integrable (Function.uncurry (fun (n : Direction) s => m.exchange b s z (velocity n)))
      (isotropic.prod (volume.restrict (Ioc u t))) := by
  have c : Continuous (Function.uncurry (fun (n : Direction) s => m.exchange b s z (velocity n))) :=
    m.continuous_exchange b continuous_const (velocity_cont.comp continuous_fst) continuous_snd
  have k := (isCompact_univ (X:=Direction)).prod (isCompact_Icc (a:=u) (b:=t))
  have j := c.continuousOn.integrableOn_compact (μ:=isotropic.prod volume) k
  have a := j.mono_set (prod_mono (Subset.refl _) Ioc_subset_Icc_self)
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at a

theorem average_exchange (b : ℝ) {u t : ℝ} (h : u ≤ t) (z : Space) :
    Integrable (fun n => ∫ s in u..t, m.exchange b s z (velocity n)) isotropic ∧
      (∫ n, (∫ s in u..t, m.exchange b s z (velocity n)) ∂isotropic) =
        ∫ s in u..t, ∫ n, m.exchange b s z (velocity n) ∂isotropic := by
  simp_rw [intervalIntegral.integral_of_le h]
  have e := m.exchange_integrable b u t z
  exact ⟨e.integral_prod_left,integral_integral_swap e⟩

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
