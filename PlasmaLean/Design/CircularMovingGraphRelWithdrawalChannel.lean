/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPrimitive
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalElectrons

/-! # Interval comparison of every activated channel -/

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

theorem reading_integrable (p : 0 < Λ)
    {B : ℝ} {f : Cell → ℝ} (m : Operation.Meter P (P.A+10*N) L B f) :
    IntegrableOn (reading r f) Retain.I := by
  have a := (Distributed.cells r).si
  have j : Measurable (Function.uncurry (fun t z => f (r.phase t z))) := by
    simpa only [one_mul,MeteredRun.phase] using (m.bounded a 1).meas
  have u : StronglyMeasurable (reading r f) :=
    j.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (vessel d (SI.light*Λ)))
  have e (t z) : ‖f (r.phase t z)‖ ≤ B := by
    have w : f (r.phase t z) ∈ Icc 0 B := m.bound _ (a.packed t z)
    rw [Real.norm_of_nonneg w.1]
    exact w.2
  have w (t) : ‖reading r f t‖ ≤ B * volume.real (vessel d (SI.light*Λ)) :=
    norm_setIntegral_le_of_norm_le_const
      (lt_top_iff_ne_top.mpr (vessel_finite d (mul_pos light_pos p))) (fun z _ => e t z)
  exact (integrableOn_const measure_Icc_lt_top.ne).mono' u.aestronglyMeasurable (ae_of_all _ w)

def allowance (d : Device τ b) (Λ : ℝ) :=
  0.000001 * (coreMass d (SI.light*Λ) + shellMass d (SI.light*Λ))

def follows (f : Cell → ℝ) (X Y : ℝ → ℝ) :=
  Tracks (coreMass d (SI.light*Λ)) (shellMass d (SI.light*Λ)) (allowance d Λ)
    (cumulative r.cells f (vessel d (SI.light*Λ))) X Y

theorem channel {B : ℝ} {f : Cell → ℝ}
    (meter : 0 ≤ P.A+10*N → Operation.Meter P (P.A+10*N) L B f)
    {X Y : ℝ → ℝ} (cx : ContinuousOn X Retain.I) (cy : ContinuousOn Y Retain.I)
    (ix : ∀ t ∈ Retain.I, f ((inventory x).cell t) = X t)
    (iy : ∀ t ∈ Retain.I, f ((inventory y).cell t) = 0.9*Y t) :
    ∀ᶠ Λ in atTop, ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      follows r f (fun t => ∫ u in (0:ℝ)..t, X u) (fun t => ∫ u in (0:ℝ)..t, Y u) := by
  obtain ⟨U,hu⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  obtain ⟨V,hv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => 0.9*Y t) Retain.I from continuousOn_const.mul cy)
  let K := max B (max U V)
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [l.eventually (relative_error d K (show (0:ℝ) < 0.000001 by norm_num)),
    eventually_gt_atTop 0] with Λ e p r
  have m := meter (Distributed.cells r).nonneg
  apply tracks_primitive (reading_integrable r p m) cx cy
  intro t ht
  have a := (Distributed.cells r).si
  have j : Measurable (Function.uncurry (fun u z => f (r.phase u z))) := by
    simpa only [one_mul,MeteredRun.phase] using (m.bounded a 1).meas
  apply le_trans _ e
  apply reading_error r p ht
    (j.comp (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id))
    _ ((hu t ht).trans (le_max_of_le_right (le_max_left ..)))
    ((hv t ht).trans (le_max_of_le_right (le_max_right ..))) m.vacuum (ix t ht) (iy t ht)
  intro z
  have w : f (r.phase t z) ∈ Icc 0 B := m.bound _ (a.packed t z)
  rw [Real.norm_of_nonneg w.1]
  exact w.2.trans (le_max_left ..)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
