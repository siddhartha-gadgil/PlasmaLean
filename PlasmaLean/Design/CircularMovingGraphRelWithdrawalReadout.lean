/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalGeometry

/-! # Two-zone approximation on every time slice of the metered run -/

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

/-- Physical, before conversion by the common reference density. -/
def reading (f : Cell → ℝ) (t : ℝ) :=
  ∫ z in vessel d (SI.light*Λ), f (r.phase t z)

theorem reading_error (p : 0 < Λ) (ht : t ∈ Retain.I) {f : Cell → ℝ} {X Y K : ℝ}
    (mf : Measurable (fun z => f (r.phase t z)))
    (bf : ∀ z, ‖f (r.phase t z)‖ ≤ K)
    (bx : ‖X‖ ≤ K) (by' : ‖0.9*Y‖ ≤ K) (vac : f 0 = 0)
    (hx : f ((inventory x).cell t) = X) (hy : f ((inventory y).cell t) = 0.9*Y) :
    |reading r f t - (coreMass d (SI.light*Λ)*X + shellMass d (SI.light*Λ)*Y)| ≤
      3*K * exposure d (SI.light*Λ) := by
  let D := SI.light*Λ
  have pd : 0 < D := mul_pos light_pos p
  have a : Measurable (Dilation.back D) := by unfold Dilation.back; fun_prop
  have i := d.v.dom.oi.measurableSet
  have o := d.v.dom.oo.measurableSet
  have h := collar_compact d.v pd (SI.light*13)
  have io : Dilation.back D ⁻¹' core d.v.R d.v.z ⊆ Dilation.back D ⁻¹' core d.v.S d.v.w :=
    preimage_mono d.v.dom.nested
  have ov : Dilation.back D ⁻¹' core d.v.S d.v.w ⊆ vessel d D :=
    preimage_mono (subset_closure.trans d.wall.gap)
  have est := slice_estimate (vessel_finite d pd) (i.preimage a) (o.preimage a)
    h.measurableSet h.measure_ne_top io ov mf bf bx by' (by
      filter_upwards [r.phase_off ht] with z g n
      specialize g n
      exact ⟨fun k => (congrArg f (g.first k)).trans hx,
        fun j k => (congrArg f (g.second j k)).trans hy,
        fun k => (congrArg f (g.outside k)).trans vac⟩)
  rw [← preimage_sdiff,Dilation.volume_scale pd i,Dilation.volume_scale pd (o.diff i),
    ← mul_assoc _ (0.9:ℝ) Y] at est
  exact est

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
