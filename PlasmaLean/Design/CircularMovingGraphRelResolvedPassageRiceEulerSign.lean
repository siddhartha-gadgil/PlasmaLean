/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerAlgebra

/-! # Kinetic tests selecting either orientation across a torus -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

/-- The time, momentum and angular chart variables of a surface reading. -/
abbrev Incident := (ℝ × Space) × Gross.Angle

namespace Chart

variable (b : Chart A X)

def mark (X : Gross.Angle → Space) (z : Incident) : Kinetic.State :=
  (z.1.1, X z.2, z.1.2)

theorem mark_cont (j : Chart A X) : Continuous (mark X) := by
  have h := j.smooth.continuous
  unfold mark
  fun_prop

/-- Positive for the selected orientation, with `σ=1` for outward. -/
def speed (i : Fin 4) (σ : ℝ) (z : Incident) :=
  -σ * ⟪SI.speed i z.1.2,b.N z.2⟫

theorem speed_cont : Continuous (b.speed i σ) := by
  have h := (SI.speed_smooth i).continuous
  have k := b.cn
  unfold speed
  fun_prop

theorem speed_eq {r s : Incident} (h : mark X r = mark X s) :
    b.speed i σ r = b.speed i σ s := by
  have a : X r.2 = X s.2 := congrArg (fun z : Kinetic.State => z.2.1) h
  have c : r.1.2 = s.1.2 := congrArg (fun z : Kinetic.State => z.2.2) h
  rw [speed,speed,b.fibre _ _ a,c]

theorem ramp {K : Set Incident} (k : IsCompact K) (i : Fin 4) (σ : ℝ)
    {ε : ℝ} (p : 0 < ε) :
    ∃ g : C(Kinetic.State,ℝ), (∀ z, g z ∈ Icc (0:ℝ) 1) ∧
      ∀ z ∈ K, (b.speed i σ z ≤ -ε → g (mark X z) = 0) ∧
        (ε ≤ b.speed i σ z → g (mark X z) = 1) := by
  let l := K ∩ {z | b.speed i σ z ≤ -ε}
  let r := K ∩ {z | ε ≤ b.speed i σ z}
  have a : IsCompact l := k.inter_right (isClosed_le b.speed_cont continuous_const)
  have c : IsCompact r := k.inter_right (isClosed_le continuous_const b.speed_cont)
  have j : Disjoint (mark X '' l) (mark X '' r) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,h,rfl⟩ ⟨v,w,f⟩
    have m : ε ≤ b.speed i σ z := le_trans w.2 (b.speed_eq f).le
    exact (not_le.mpr (neg_lt_self p)) (m.trans h.2)
  obtain ⟨g,d,e,t⟩ := exists_continuous_zero_one_of_isClosed
    (a.image b.mark_cont).isClosed (c.image b.mark_cont).isClosed j
  exact ⟨g,t,fun z u => ⟨fun w => d ⟨z,⟨u,w⟩,rfl⟩,fun w => e ⟨z,⟨u,w⟩,rfl⟩⟩⟩

end Chart

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
