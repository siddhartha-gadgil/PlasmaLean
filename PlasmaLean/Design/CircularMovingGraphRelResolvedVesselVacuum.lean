/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedQuiet

/-! # Vacuum throughout the unmodified vessel, including the exterior of both gas regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ContDiff RealInnerProductSpace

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

def shieldVessel (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  expand Λ v.W ∩ shield v W w Λ

theorem shieldVessel_open : IsOpen (shieldVessel v W w Λ) :=
  (v.wall.wall.op.preimage (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop)).inter
    shield_open

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem vessel_vacuum (t : ℝ) : VacuumField (shieldVessel v W w Λ) (d.magneticAt t) := by
  let U := shieldVessel v W w Λ
  have o : IsOpen U := shieldVessel_open
  have e : EqOn (d.magneticAt t) (LaunchStress.magnetic v w Λ) U :=
    fun _ i => (d.quiet_fields t i.2).2
  have r (a : Space) (i : a ∈ U) : fderiv ℝ (d.magneticAt t) a =
      fderiv ℝ (LaunchStress.magnetic v w Λ) a :=
    (e.eventuallyEq_of_mem (o.mem_nhds i)).fderiv_eq
  refine ⟨o,?_,?_,?_⟩
  · apply ContDiffOn.congr _ e
    obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
    have h : MapsTo (Dilation.back Λ) U Ω := fun _ i =>
      sub (interior_subset (v.wall.wall.inside (subset_closure i.1)))
    have c : ContDiff ℝ 2 (Dilation.back Λ) := by unfold Dilation.back; fun_prop
    exact (d.initial.field.of_le (by norm_num : (2:WithTop ℕ∞) ≤ ∞)).contDiffOn.add
      (vac.contDiffOn.comp c.contDiffOn h)
  · intro a i
    rw [fieldDiv,r a i,← fieldDiv]
    exact (d.initial.total_field a (subset_closure i.1)).2.1
  intro a i
  have s := (away_modified (shield_out i.2 (by norm_num : (13:ℝ) ≤ 23)) a
    (mem_closedBall_self (by norm_num))).2
  rw [fieldCurl,r a i,← fieldCurl,(d.initial.total_field a (subset_closure i.1)).2.2,
    ← d.initial.current a]
  exact (d.initial.off a s).2.1

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
