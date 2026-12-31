/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueError

/-! # Local identification on the three unchanged regions -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

theorem exact_patches (h : Chamber d L hi) (j : Isotropic d L hi Y)
    (g : Radials b y L hi) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ expand Λ W →
      ∀ᵐ p ∂Species.μ, Y t (z, p) = sharpCells x y Λ t z p := by
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  have i := Sharp.inner_meas v Λ
  have o := Sharp.outer_meas v Λ
  have a := h.localize j g.core.ref (m.inter i) (ae_of_all _ fun _ e =>
    core_seed d _ e.2 e.1 _) _ ht
  have b := h.localize j g.shell.ref (m.inter (o.diff i)) (ae_of_all _ fun _ e =>
    shell_seed d _ e.2 e.1 _) _ ht
  have e := h.localize j g.vacuum.ref (m.inter o.compl) (ae_of_all _ fun z k => by
    rw [show radialSeed _ _ _ z = _ from seed_off d k.1 z.2]
    have u : Λ⁻¹ • z.1 ∉ outsideRegion v := k.2
    have v' : Λ⁻¹ • z.1 ∉ inside v := fun j => u (v.v.dom.nested j)
    rw [LaunchStress.step,ite_eq_right v',ite_eq_right u]
    simp [value,distribution]) _ ht
  filter_upwards [Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod b,
    Measure.ae_ae_of_ae_prod e] with z i o l w
  filter_upwards [i,o,l,g.core.ref.agrees t ht,g.shell.ref.agrees t ht,
    g.vacuum.ref.agrees t ht] with p a b e u k s
  unfold sharpCells
  split
  · next r => exact (a ⟨w,r⟩).trans u.symm
  next n =>
    split
    · next r => exact (b ⟨w,r,n⟩).trans k.symm
    next r => exact (e ⟨w,r⟩).trans s.symm

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
