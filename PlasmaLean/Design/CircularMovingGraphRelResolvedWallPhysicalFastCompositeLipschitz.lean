/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositePairs

/-! # Charge-sensitive Lipschitz estimates for both gated sources -/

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

def PhaseBound (η : ℝ) (G : Space → Species.Momentum → ℝ) :=
  ∃ D : Species.Phase → ℝ, Bound D η ∧ ∀ᵐ z, ∀ᵐ p ∂Species.μ, D (z,p) = G z p

def PhaseRead (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (g : Cell → Species.Momentum → ℝ) :=
  ∃ K ≥ (0:ℝ), ∀ {X U : Total} {η : ℝ}, Population b L X →
    Population b L U → Along X U η →
      PhaseBound (K*η) (fun z p => g (atPoint X z) p - g (atPoint U z) p)

theorem Population.frame {X : Total} (h : Population b L X) :
    ∀ᵐ z, Box (b.P.A+10*b.N) (atPoint X z) ∧ Ceiling fuels b.P.A (atPoint X z) :=
  h.pack.mono fun _ m => by obtain ⟨_,q,r,_⟩ := m; exact ⟨q,r⟩

theorem Population.raw {X : Total} (h : Population b L X) (a : TrialSource b hi)
    (f : L ≤ F) : ∀ᵐ z : Space, ∀ᵐ p ∂Species.μ,
      Angular.collision a 0 X (z,p) = rawLaw v.a.p b.P (atPoint X z) p := by
  let m := Sensors.radial _ b.box F hi
  filter_upwards [h.pack,Angular.collision_law (s:=m) (b:=v.a.p) a h.frame 0] with z j w
  obtain ⟨_,q,k,i⟩ := j
  have u : ∀ᵐ p ∂Species.μ, m.v.χ p.2 * atPoint X z p = atPoint X z p := by
    filter_upwards [i] with p g
    by_cases t : p.2 ∈ closedBall (0:Space) L
    · have j : m.v.χ p.2 = 1 :=
        Transfer.Window.outer_plateau _ b.box F p.2 ((mem_closedBall_zero_iff.mp t).trans f)
      rw [j,one_mul]
    rw [g t,mul_zero]
  exact EventuallyEq.trans w (m.raw_eq v.a.p b.P q k rfl u)

theorem raw_read (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A+7000 ≤ F) (f : L ≤ F) : PhaseRead b L (rawLaw v.a.p b.P) := by
  obtain ⟨a⟩ := b.source F hi
  obtain ⟨C,j,k⟩ := costAt b L hi
  refine ⟨C,j,?_⟩
  intro X U η m n l
  refine ⟨_,collision_bound a k j m.square n.square m.trunc n.trunc l 0,?_⟩
  filter_upwards [m.raw a f,n.raw a f] with z g h
  exact EventuallyEq.sub g h

theorem fusion_read (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A+7000 ≤ F) (f : L ≤ F) : PhaseRead b L (fusion v.a.p b.P) := by
  obtain ⟨n⟩ := b.source F hi
  let m := Sensors.radial _ b.box F hi
  let q := Spatial.chargeUnit ε
  obtain ⟨N,Q,⟨l⟩⟩ := reaction_term b.P (m.theta v.a.p) q
  let a := l.source n.safe.start 10 (le_refl Q)
  obtain ⟨C,j,k⟩ := Angular.cost (q:=charges q) (T:=10) (ρ:=b.P.loss) (M:=b.P.A)
    (N:=N) (P:=Q) (Lift.collision L b.P (m.theta v.a.p))
  refine ⟨C,j,?_⟩
  intro X U η X₀ U₀ r
  have c := k a 0 _ _ (erase_mem X₀.square) (erase_mem U₀.square)
    (erase_truncated X₀.trunc) (erase_truncated U₀.trunc)
  refine ⟨_,c.mono (mul_le_mul_of_nonneg_left (Bound.le r) j),?_⟩
  filter_upwards [fusion_phase (hi:=hi) (b:=b) f a X₀.trunc X₀.frame 0,
    fusion_phase (hi:=hi) (b:=b) f a U₀.trunc U₀.frame 0] with z g h
  exact EventuallyEq.sub g h

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
