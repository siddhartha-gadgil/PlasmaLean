/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourceGap

/-! # Strong L¹ in time and L² in spacetime rates on every prefix -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

structure Tracking (Z V : ℝ → RelJump.Square) (C η : ℝ) : Prop where
  meas : StronglyMeasurable Z
  cont : ContinuousOn V (Icc (0:ℝ) 10)
  point : ∀ t ∈ Icc (0:ℝ) 10, dist (Z t) (V t) ≤ C * wave η t

variable {V Z : ℝ → RelJump.Square} {C t : ℝ}

theorem Tracking.prefix (j : Tracking Z V C η) (c : 0 ≤ C) (e : η ∈ Ioc (0:ℝ) 1)
    (p : t ∈ Icc (0:ℝ) 10) :
    IntegrableOn Z (Ioc 0 t) ∧ IntegrableOn V (Ioc 0 t) ∧
    (∫ s in Ioc (0:ℝ) t, dist (Z s) (V s)) ≤ 10.5*C*η ∧
    IntegrableOn (fun s => (dist (Z s) (V s))^2) (Ioc 0 t) ∧
    (∫ s in Ioc (0:ℝ) t, (dist (Z s) (V s))^2) ≤ 21*(C*η)^2 := by
  have k : Ioc 0 t ⊆ Icc (0:ℝ) 10 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right p.2)
  have b : IntegrableOn V (Ioc 0 t) := j.cont.integrableOn_Icc.mono_set k
  have m : AEStronglyMeasurable (fun s => dist (Z s) (V s)) (volume.restrict (Ioc 0 t)) :=
    j.meas.aestronglyMeasurable.dist b.aestronglyMeasurable
  have g : ∀ᵐ s ∂volume.restrict (Ioc 0 t), dist (Z s) (V s) ≤ C*wave η s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s l => j.point s (k l)
  have h : IntegrableOn (wave η) (Ioc 0 t) :=
    ((wave_continuous η).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h₂ : IntegrableOn (fun s => wave η s ^ 2) (Ioc 0 t) :=
    (((wave_continuous η).pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have i := (h.const_mul C).mono' m (g.mono fun _ u =>
    (Real.norm_of_nonneg dist_nonneg).trans_le u)
  have g₂ : ∀ᵐ s ∂volume.restrict (Ioc 0 t), dist (Z s) (V s)^2 ≤ C^2*wave η s^2 :=
    g.mono fun _ u => (pow_le_pow_left₀ dist_nonneg u 2).trans_eq (mul_pow _ _ _)
  have i₂ := (h₂.const_mul (C^2)).mono' (m.pow 2)
    (g₂.mono fun _ u => (Real.norm_of_nonneg (sq_nonneg _)).trans_le u)
  have z : IntegrableOn (Z-V) (Ioc 0 t) := by
    apply i.mono' (j.meas.aestronglyMeasurable.sub b.aestronglyMeasurable)
    filter_upwards with s
    rw [Pi.sub_apply,dist_eq_norm]
  refine ⟨by simpa only [sub_add_cancel] using z.add b,b,
    (integral_mono_ae i (h.const_mul C) g).trans ?_,i₂,
    (integral_mono_ae i₂ (h₂.const_mul (C^2)) g₂).trans ?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (wave_price e p) c).trans_eq (by ring)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (wave_square e p) (sq_nonneg C)).trans_eq (by ring)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
