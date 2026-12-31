/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffPatch

/-! # Strict positivity of each physical diffusion coefficient on a paid preparation -/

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


namespace Inventory
open scoped Pointwise
open WallDiffusion

variable {A D : Set Space} {i : Fin 4} {t K : ℝ}

theorem contains_plasma (d : Loaded b W S w Λ) :
    scaledOuter v.v Λ ⊆ window (domain b.R Λ) := by
  intro z p
  have q := mem_closedBall_zero_iff.mp
    (b.volume d.length d.thin (Metric.self_subset_thickening d.width _ p))
  refine ⟨SI.light • z,?_,inv_smul_smul₀ light_pos.ne' z⟩
  rw [domain,mem_ball_zero_iff,radius,norm_smul,Real.norm_eq_abs,abs_of_pos light_pos]
  have j : ‖z‖ ≤ |Λ*b.R+10| := by linarith [le_abs_self (Λ*b.R+10)]
  exact lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left j light_pos.le) zero_lt_one

theorem powered_patch (d : Loaded b W S w Λ) (z : Surplus d y) :
    volume ((expand Λ W)ᶜ ∩ scaledInner v.v Λ) ≠ 0 ∨
    volume ((expand Λ W)ᶜ ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) ≠ 0 := by
  by_contra! p
  have m : 0 ≤ inventorySize x J ε w Λ S :=
    integral_nonneg fun a => integral_nonneg fun u => (d.initial.cap (a,2,u)).1
  simp only [Surplus,referenceYield,Measure.real,p.1,p.2,ENNReal.toReal_zero,zero_mul,
    add_zero,mul_zero] at z
  exact (not_lt_of_ge (by positivity)) z

end Inventory

/-- An unaffected part of either pressure region suffices. The static gain
criterion already guarantees such a patch, even for thermal helium. -/
theorem Chamber.diffusion_pos (h : Chamber d L hi) (g : Isotropic d L hi Y)
    (cover : Covers b y) (fl : L ≤ F) (mw : MeasurableSet W)
    (s : Surplus d y) (i : Fin 4) :
    0 < Inventory.diffusion (domain b.R Λ) Y i := by
  obtain ⟨a⟩ := radials b cover h.room fl hi
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  have k := Sharp.inner_meas v Λ
  have o := (Sharp.outer_meas v Λ).diff k
  have j := Inventory.contains_plasma d
  rcases Inventory.powered_patch d s with t|t
  · exact Inventory.patch h g (regular _ _) a.cfg a.shared.inner (m.inter k) t
      (fun _ n => j (v.v.nested (subset_closure n.2)))
      (fun _ n => core_seed d _ n.2 n.1) i
  exact Inventory.patch h g (regular _ _) a.cfg a.shared.outer (m.inter o) t
    (fun _ n => j n.2.1) (fun _ n => shell_seed d _ n.2 n.1) i

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
