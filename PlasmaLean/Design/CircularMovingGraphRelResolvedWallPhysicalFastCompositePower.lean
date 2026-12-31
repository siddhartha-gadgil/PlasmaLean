/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeSpectra

/-! # Spatially resolved power readings at fixed angular scattering -/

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

open Rel.Kernel.Local

def eventWeight := place 5 (fun _ => 1)

theorem event_cont : Continuous eventWeight :=
  continuous_prod_of_discrete_left.mpr (Operation.slot_cont _ continuous_const)

theorem event_power {A : Calibrated} {P : Parameters} {U : Cell} (h : Packed P M L U) :
    powerTest A P eventWeight U = Operation.events A P U := by
  rw [powerTest,eventWeight,Operation.slot,← (Operation.counts A h).2.2.2.2.2]
  apply integral_congr_ae
  filter_upwards with p
  simp [fusion,rawLaw,Reaction.place]

structure Across (f : Space → ℝ) (t : ℝ) : Prop where
  mem : MemLp f 2 volume
  square : (∫ z, f z ^ 2) ≤ t^2

variable {f g : Space → ℝ} {A C : ℝ}

theorem Across.sub (a : Across f C) (b : Across g C) :
    Across (f - g) (2*C) := by
  have h := a.mem.sub b.mem
  have l : (∫ z, (f z - g z)^2) ≤ ∫ z, 2*(f z)^2 + 2*(g z)^2 :=
    integral_mono h.integrable_sq
      ((a.mem.integrable_sq.const_mul 2).add (b.mem.integrable_sq.const_mul 2))
        (fun z => by dsimp; nlinarith only [sq_nonneg (f z + g z)])
  rw [integral_add (a.mem.integrable_sq.const_mul 2) (b.mem.integrable_sq.const_mul 2),
    integral_const_mul,integral_const_mul] at l
  exact ⟨h,l.trans (by linarith only [a.square,b.square])⟩

theorem Across.congr (a : Across f C) (h : f =ᵐ[volume] g) : Across g C :=
  ⟨a.mem.ae_eq h,(integral_congr_ae (h.symm.pow_const 2)).trans_le a.square⟩

theorem Across.mono (a : Across f A) (u : 0 ≤ A) (v : A ≤ C) : Across f C :=
  ⟨a.mem,a.square.trans (pow_le_pow_left₀ u v _)⟩

def PulseRead (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (a : Cell → ℝ) :=
  ∃ K ≥ (0:ℝ), ∀ {X U : Total} {η : ℝ}, Population b L X →
    Population b L U → Along X U η →
      Across (fun z => a (atPoint X z) - a (atPoint U z)) (K*η)

theorem pulse_read (b : Family J x (Spatial.chargeUnit ε) M 10)
    (hi : Rel.Collision.A+7000 ≤ F) (f : L ≤ F)
    {g : Species.Momentum → ℝ} {a : Cell → ℝ} (l : Continuous g)
    (j : ∀ {U}, Packed b.P (b.P.A+10*b.N) L U → powerTest v.a.p b.P g U = a U) :
    PulseRead b L a := by
  obtain ⟨C,p,k⟩ := fusion_read b hi f
  obtain ⟨w,m,i⟩ := power_detector b.P l
  let B := ∫ x, (w x)^2 ∂Species.μ
  have q : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C*Real.sqrt B,by positivity,?_⟩
  intro X U η d e t
  obtain ⟨D,n,y⟩ := k d e t
  obtain ⟨u,b⟩ := moment_bound n m
  have r : Across (moment D w) (C * Real.sqrt B * η) := by
    exact ⟨u,b.trans_eq (by rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt q]; unfold B; ring)⟩
  apply r.congr
  filter_upwards [d.pack,e.pack,y] with z x u v
  rw [← j x,← j u]
  exact i x.fuel u.fuel _ _ v

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
