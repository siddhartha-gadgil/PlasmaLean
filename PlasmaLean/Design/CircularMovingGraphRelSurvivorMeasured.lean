/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorAccuracy

/-! # Measured event counts on every subinterval of the pulse -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)


theorem count_tracks (p : 0 < Λ) {δ : ℝ}
    (bound : ∀ t ∈ Retain.I, |reading r (Operation.events d.a.p P) t / initial r -
      (coreWeight d*x.control.r.rate t + (1-coreWeight d)*y.control.r.rate t)| ≤ δ) :
    Tracks (coreWeight d) (1-coreWeight d) δ
      (fun t => total r (Operation.events d.a.p P) t / initial r)
      x.s.burn y.s.burn := by
  have m := Operation.events_meter (P:=P) (L:=L) d.a.p (Distributed.cells r).nonneg
  have a := reading_integrable r p m
  have i : IntegrableOn (fun t => reading r (Operation.events d.a.p P) t / initial r)
      Retain.I := Integrable.div_const a _
  have e := tracks_primitive i x.control.r.cR y.control.r.cR bound
  simp only [intervalIntegral.integral_div] at e
  refine ⟨e.start,x.s.zb,y.s.zb,e.regular,?_⟩
  intro s t hs ht le
  rw [x.s.events hs,x.s.events ht,y.s.events hs,y.s.events ht]
  exact e.inc hs ht le

/-- Error tolerance chosen before the device size. -/
theorem weighted_window {w₀ u v w : ℝ} (h : w₀ ∈ Icc 0 1)
    (x : 2*u ∈ Icc 0.10358 0.115319) (y : 2*v ∈ Icc 0.093222 0.104998)
    (e : |w-(w₀*u+(1-w₀)*v)| ≤ 0.0000004) :
    2*w ∈ Ioo (0.1035*w₀+0.0932*(1-w₀)) (0.1154*w₀+0.1050*(1-w₀)) := by
  have k := sub_nonneg.mpr h.2
  constructor
  · linarith only [(abs_le.mp e).1,h.1,
      mul_le_mul_of_nonneg_left x.1 h.1,mul_le_mul_of_nonneg_left y.1 k]
  linarith only [(abs_le.mp e).2,h.1,
    mul_le_mul_of_nonneg_left x.2 h.1,mul_le_mul_of_nonneg_left y.2 k]

theorem gain_window {w₀ U T : ℝ} (h : w₀ ∈ Icc 0 1)
    (e : 2*T/U ∈ Ioo (0.1035*w₀+0.0932*(1-w₀)) (0.1154*w₀+0.1050*(1-w₀))) :
    17589*T/(50*U) ∈ Ioo 16.39 20.30 := by
  rw [show 17589*T/(50*U) = 175.89*(2*T/U) by rw [div_mul_eq_div_div,← mul_div_assoc]; ring]
  constructor <;> linarith only [h.1,h.2,e.1,e.2]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
