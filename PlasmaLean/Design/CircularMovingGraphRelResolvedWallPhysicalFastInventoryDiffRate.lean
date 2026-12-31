/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffRead

/-! # Diffusive scaling of the thermal occupation on the charged pulse -/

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


open Inventory WallDiffusion

/-- At a fixed physical observation volume one charged threshold controls
the four occupation traces, with arbitrary neutron scattering. -/
theorem Charged.Controlled.diffusion_rate_on (f : Charged.Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) {D : Set Space} (z : Cuts.Regular D) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K) (i : Fin 4),
      |(∫ u, diffusivity i u.2.2 ∂occupied D r.system i 0 10) - diffusion D Y i| ≤ C * η := by
  obtain ⟨H,p,B,c,j⟩ := controlled_read f h y
  let R := ∑ i, Inventory.scale D L B i
  have n : 0 ≤ R := Finset.sum_nonneg fun i _ => scale_nonneg D L c.le i
  refine ⟨H,p,10 * R + 1,by positivity,?_⟩
  intro η e α a m K r i
  obtain ⟨k,v⟩ := Inventory.observed r z i
  have l := (predicted_time z h y i).const_mul ((10:ℝ)^20 * SI.light^3)
  rw [v,Inventory.diffusion,← integral_sub k (l.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    ← Real.norm_eq_abs]
  apply le_trans (norm_setIntegral_le_of_norm_le_const
    (C:=R*η) (measure_Ioc_lt_top (μ:=volume)) ?_)
  · rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10-0)]
    nlinarith only [e.1]
  intro t g
  rw [Real.norm_eq_abs]
  apply (j η e α a m r t (Ioc_subset_Icc_self g) i D z).trans
  exact mul_le_mul (Finset.single_le_sum
    (f:=Inventory.scale D L B) (fun k _ => scale_nonneg D L c.le k)
      (Finset.mem_univ i)) (min_le_right ..) (le_min g.1.le e.1.le) n

/-- The same estimate for the complete observation domain of the charged pulse. -/
theorem Charged.Controlled.diffusion_rate (f : Charged.Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K) (i : Fin 4),
      |(∫ u, diffusivity i u.2.2 ∂occupied (domain b.R Λ) r.system i 0 10) -
        diffusion (domain b.R Λ) Y i| ≤ C * η :=
  f.diffusion_rate_on h y (regular _ _)

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
