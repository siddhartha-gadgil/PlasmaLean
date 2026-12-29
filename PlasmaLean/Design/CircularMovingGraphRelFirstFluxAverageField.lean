/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxChargeIdentity

/-! # Charge transfer and outward electric flux on each physical cut -/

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
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
variable {t k area : ℝ}

/-- Gauss' law normalized by the physical area of the observed chart.
Here ε is the reference permittivity, k ε the physical permittivity. -/
def averageField (k area : ℝ) (D : Set Space) (t : ℝ) :=
  Cuts.mass (region k D) (channel k k⁻¹ r.input.state.charge) t /
    ((k*ε)*(k^2*area))

theorem net_enclosed (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (q : 0 < k) (a : t ∈ Icc 0 (k*10)) :
    netCharge r k area D t =
      -Cuts.mass (region k D) (channel k k⁻¹ r.input.state.charge) t / (k^2*area) := by
  have j := net_export r n u s (clock_time q a)
  rw [amount q u.op.measurableSet,← mul_neg,← j,netCharge]
  simp only [perArea,outflow_counts r n _ q u.op.measurableSet]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem average_eq (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (q : 0 < k) (a : t ∈ Icc 0 (k*10)) :
    averageField r k area D t = -(netCharge r k area D t)/(k*ε) := by
  rw [net_enclosed r n u s q a,averageField,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  rw [mul_inv]
  ring

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
