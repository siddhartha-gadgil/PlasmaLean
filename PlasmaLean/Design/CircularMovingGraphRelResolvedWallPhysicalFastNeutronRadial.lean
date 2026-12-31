/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedTime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRotation

/-! # Rotation invariance of the limiting neutron source -/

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

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

def turn (G : Space ≃ₗᵢ[ℝ] Space) (z : Point) : Point := (z.1,G z.2)

theorem turn_mp (G : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (turn G) volume volume :=
  (MeasurePreserving.id volume).prod G.measurePreserving

theorem turn_source (y : Isotropic d L hi Y) (g : RadialHistory b Y V)
    (G : Space ≃ₗᵢ[ℝ] Space) (p : s ∈ Ioo (0:ℝ) 10) :
    ∀ᵐ z, neutron (V s) (turn G z) = neutron (V s) z := by
  have z : (fun t => rotation G (Y t)) =ᶠ[𝓝 s] Y := by
    filter_upwards [Ioo_mem_nhds p.1 p.2] with t u
    exact Lp.ext ((rotation_ae G (Y t)).trans (y.radial t (Ioo_subset_Icc_self u) G))
  have v := g.2.1 s p
  have h := (rotation G).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s v
  have j : rotation G (V s) = V s := (h.congr_of_eventuallyEq z.symm).unique v
  have e := rotation_ae G (V s)
  rw [j] at e
  have a := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod
    (slot_mp.quasiMeasurePreserving.ae e)) (5:Fin 6)
  filter_upwards [(turn_mp G).quasiMeasurePreserving.ae (neutron_ae (V s)),
    a,neutron_ae (V s)] with q f i k
  exact f.trans (i.symm.trans k.symm)

def reverse : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ

theorem reverse_reverse (z : Point) : turn reverse (turn reverse z) = z := by
  change (z.1,- -z.2) = z
  rw [neg_neg]

theorem reverse_speed (p : Space) : speed (reverse p) = -speed p := by
  change speed (-p) = -speed p
  simp [speed,Average.V,Collision.H]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
