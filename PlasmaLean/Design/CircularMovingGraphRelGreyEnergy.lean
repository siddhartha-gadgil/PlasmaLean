/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyMean

/-! # Conservation along each ray and the angular exchange term -/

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

/-- Signed power entering the photon field in one direction with
isotropic local emissivity. -/
def exchange (b t : ℝ) (z v : Space) :=
  m.emission t z - m.rate t z * m.intensity b t z v

/-- The radiation energy at any two instants along a single
characteristic differs by the net power delivered along that ray. -/
theorem conservation (b u t : ℝ) (x v : Space) :
    (∫ s in u..t, m.exchange b s (x+s • v) v) =
      m.intensity b t (x+t • v) v - m.intensity b u (x+u • v) v := by
  have e : Continuous (fun s : ℝ => (s,x+s • v)) := by fun_prop
  have c : Continuous (fun s => m.exchange b s (x+s • v) v) :=
    (m.cj.comp e).sub ((m.ca.comp e).mul
      (m.continuous_intensity _ (by fun_prop) continuous_const continuous_id))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => m.intensity b s (x+s • v) v)
    (fun s _ => m.transport b s x v) (c.intervalIntegrable _ _)

end Medium

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L t : ℝ} (r : Regime m S R L)
include r

/-- Exactly the signed exchange in the transfer equation is debited
from the electron ledger. -/
theorem net (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    Integrable (fun n => m.exchange (S 0) t z (velocity n)) isotropic ∧
    (∫ n, m.exchange (S 0) t z (velocity n) ∂isotropic) = m.loss (S 0) t z := by
  have i := (r.integrable ht z).const_mul (m.rate t z)
  refine ⟨(integrable_const _).sub i,?_⟩
  unfold Medium.exchange
  rw [integral_sub (integrable_const _) i,integral_const_mul]
  simp [Medium.loss,Medium.mean]

theorem initial_loss (z : Space) : m.loss (S 0) 0 z = 0 := by
  rw [Medium.loss,Medium.initial_mean,r.balance _ (by norm_num),sub_self]

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
