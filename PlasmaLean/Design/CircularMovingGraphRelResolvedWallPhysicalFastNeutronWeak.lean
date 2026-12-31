/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRhs

/-! # Neutron Duhamel identity against compact terminal tests -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

theorem move_zero (N : Cloud) : move 0 N = N := by
  apply Lp.ext
  filter_upwards [move_ae 0 N] with z v
  simpa [shift_zero] using v

theorem weak (r : Physical d L hi α K) (a : α 5=0) (p : T ∈ Icc (0:ℝ) 10)
    (i : IntegrableOn Z (Ioc 0 T))
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    {X : RelJump.Square} (j : ∀ᵐ z, ∀ᵐ w ∂Species.μ, X (z,w) = r.cells T z w)
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) {Φ : Cloud} (e : ⇑Φ =ᵐ[volume] φ) :
    ⟪Φ,neutron X⟫ = ⟪Φ,cloud Z T⟫ := by
  have q := pair (D:=fun z => ⇑(r.cells T z)) (T:=T) e p j
  rw [sub_self,move_zero,balance r a p c k] at q
  rw [← q,cloud,← integral_inner (flight_int i) Φ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right p.2)
    r.traces.slices,ae_restrict_mem measurableSet_Ioc] with s hs st
  have h : s ∈ Icc (0:ℝ) 10 := ⟨st.1.le,st.2.trans p.2⟩
  exact pair (T:=T) (D:=fun z => (rawLaw v.a.p b.P (Transport.stateAt L r.evolution.g s z)))
    (X:=Z s) e h (by
    filter_upwards [hs,src s h] with z h g
    rwa [h] at g)

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
