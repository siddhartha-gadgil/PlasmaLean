/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRead
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronConvex

/-! # Exact regional balance for weighted neutron counts -/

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

def emitted (r : Physical d L hi α K) (A : Set Space) (q : Space → ℝ) (t : ℝ) :=
  ∫ s in Ioc (0:ℝ) t, ∫ z in A, ∫ p : Space,
    rawLaw v.a.p b.P (r.cells s z) (5,p) * q p

def inventory (r : Physical d L hi α K) (A : Set Space) (q : Space → ℝ) (t : ℝ) :=
  ∫ z in A, ∫ p : Space, r.cells t z (5,p) * q p

theorem observed {G : Space → Space → ℝ} {U : Cloud} (a : MeasurableSet A)
    (e : ⇑R =ᵐ[volume] screen A q) (h : ∀ᵐ z, ∀ᵐ p, U (z,p) = G z p) :
    ⟪R,U⟫ = ∫ z in A, ∫ p, G z p * q p := by
  rw [MeasureTheory.L2.inner_def,← integral_indicator a]
  simp only [RCLike.inner_apply,conj_trivial]
  have j := (Lp.memLp U).integrable_mul (Lp.memLp R)
  refine (integral_prod (fun z => U z * R z) j).trans ?_
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod e,h] with z x b
  by_cases i : z ∈ A
  · rw [indicator_of_mem i]
    apply integral_congr_ae
    filter_upwards [x,b] with w f k
    simp [f,k,screen,i]
  rw [indicator_of_notMem i]
  apply integral_eq_zero_of_ae
  filter_upwards [x] with w f
  simp [f,screen,i]

theorem count_emitted (r : Physical d L hi α K)
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) (p : t ∈ Icc (0:ℝ) 10)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s)) :
    count (fun _ => R) Z t = emitted r A q t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  apply observed a e
  filter_upwards [Measure.ae_ae_of_ae_prod (neutron_ae (Z s)),
    src s ⟨h.1.le,h.2.trans p.2⟩] with z f g
  filter_upwards [f,species_ae g (5:Fin 6)] with w i j
  exact i.trans j

theorem physical_balance (r : Physical d L hi α K)
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (n : ∀ i, 0 ≤ α i) (m : α 5 = 0) (p : t ∈ Icc (0:ℝ) 10)
    (src : ∀ s ∈ Icc (0:ℝ) 10, Charged.SourceAt v.a.p b.P (r.cells s) (Z s))
    (i : IntegrableOn Z (Ioc 0 t)) :
    actual r A q true t - actual r A q false t =
      emitted r A q t - inventory r A q t := by
  have h := balance a e i
  rw [count_actual r a e _ p src,count_actual r a e _ p src,count_emitted r a e p src,
    observed a e (cloud_actual r n m p i src)] at h
  exact h

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
