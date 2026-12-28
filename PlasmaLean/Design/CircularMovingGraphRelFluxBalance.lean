/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxAverage

/-! # Exact separation of stored radiation and transported energy -/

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

theorem angular (b t : ℝ) (z : Space) :
    Integrable (fun n => m.intensity b t z (velocity n)) isotropic :=
  integrableOn_univ.mp ((m.direction_cont _ _ _).continuousOn.integrableOn_compact isCompact_univ)

theorem exchange_mean (b t : ℝ) (z : Space) :
    (∫ n, m.exchange b t z (velocity n) ∂isotropic) = m.loss b t z := by
  unfold exchange
  rw [integral_sub (integrable_const _) ((m.angular b t z).const_mul _),integral_const_mul]
  simp [loss,mean]

theorem drift_integrable (b : ℝ) {u t : ℝ} (h : u ≤ t) (z : Space) :
    Integrable (fun n => m.drift b u t z (velocity n)) isotropic := by
  simp_rw [drift_eq]
  exact (m.average_exchange b h z).1.add ((m.angular b u z).sub (m.angular b t z))

/-- The same signed rate as in the matter equation is spent on
retained radiation and outward transport. Inward transport has
negative sign. No spatial regularity beyond continuity is used. -/
theorem local_balance (b : ℝ) {u t : ℝ} (h : u ≤ t) (z : Space) :
    m.mean b t z - m.mean b u z + m.exportDensity b u t z = ∫ s in u..t, m.loss b s z := by
  obtain ⟨i,e⟩ := m.average_exchange b h z
  unfold exportDensity
  simp_rw [drift_eq]
  rw [integral_add (g:=fun n => m.intensity b u z (velocity n)-m.intensity b t z (velocity n)) i ((m.angular b u z).sub (m.angular b t z)),
    integral_sub (m.angular b u z) (m.angular b t z),e]
  simp_rw [exchange_mean]
  unfold mean
  ring

theorem energy_prefix (b : ℝ) {t : ℝ} (h : 0 ≤ t) (z : Space) :
    m.mean b t z + m.exportDensity b 0 t z = b + ∫ s in (0:ℝ)..t, m.loss b s z := by
  have e := m.local_balance b h z
  rw [initial_mean] at e
  linarith only [e]

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
