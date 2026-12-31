/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronPair

/-! # The unregularized equation gives an exact ballistic balance -/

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

open FieldData

theorem no_launch (d : Loaded b W S w Λ) (T : ℝ) (φ : Point → ℝ) :
    initialMoment (probe T φ) d.profile.data.total = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [d.profile.data.law] with z h
  rw [h]
  rcases z with ⟨x,i,p⟩
  by_cases e : i = 5
  · subst i
    rw [Charged.launch_zero,zero_mul]
    rfl
  simp [eval,probe,e]

theorem no_angle (a : α 5 = 0) (r : Physical d L hi α K)
    (T : ℝ) (φ : Point → ℝ) :
    angularLimit T L r.evolution.g (probe T φ) (fun i x => α i / x^3) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with z
  exact free_angle T φ _ (fun _ => by simp [a]) z _

theorem no_force (r : Physical d L hi α K) (p : T ∈ Icc (0:ℝ) 10)
    (c : ContDiff ℝ 2 φ)
    (U : ℝ → Space → MaxwellGroup.Fiber) (H : Space → Space) :
    streamField masses (charges (Spatial.chargeUnit ε)) T L r.evolution.g
      (probe T φ) U H = 0 := by
  rw [streamField,intervalIntegral.integral_of_le p.1]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply integral_eq_zero_of_ae
  filter_upwards with x
  apply integral_eq_zero_of_ae
  filter_upwards with y
  rw [free_stream _ T c ⟨ht.1.le,ht.2.trans p.2⟩,mul_zero]
  rfl

theorem balance (r : Physical d L hi α K) (a : α 5 = 0)
    (p : T ∈ Icc (0:ℝ) 10) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    (∫ x : Space, ∫ y, r.cells T x y *
        cellTest (probe T φ) (WithLp.toLp 2 (T,x)) y ∂Species.μ) =
      ∫ s in Ioc (0:ℝ) T, unrestricted v.a.p b.P L r.evolution.g (probe T φ) s := by
  have h := r.traces.trace T p _ (probe_test T c k) (probe_smooth T c)
  rw [kineticRHS,no_launch d,no_angle a r,no_force r p c,zero_add,add_zero,add_zero,
    intervalIntegral.integral_of_le p.1] at h
  exact h

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
