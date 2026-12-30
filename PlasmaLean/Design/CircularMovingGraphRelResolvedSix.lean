/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDaughters

/-! # The six physical equations and their source readings for a balanced pulse -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current
  Gross.Action Gross.Marks
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Dilute Dilute.ReactionLaw

variable {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

def Measurement.input (r : Measurement d) := Operation.input r.system v.a.p b.P r.cells

theorem Measurement.equations (r : Measurement d) (p : ∀ i, 0 ≤ α i) :
    Six (Dilute.region 1 (Dilation.back (SI.light*Λ) ⁻¹' v.W)) 1 v.a.p b.P
      (ReactionLaw.distribution 1 r.cells) (Dilute.field 1 r.system.E) (Dilute.field 1 r.system.B) α := by
  obtain ⟨u,z,g,h⟩ := r.daughters p
  have e := ReactionLaw.daughter one_pos g
  rw [← ReactionLaw.acceleration_eq] at e
  have n := ReactionLaw.daughter one_pos h
  have q : pull 1 (1:ℝ)⁻¹ (0 : PhaseMoment.Field Space) = 0 := by
    funext t x p
    simp [pull]
  rw [q] at n
  have m := ReactionLaw.model v.a.p b.P one_pos r.thermal
  exact ⟨fun i => ReactionLaw.thermal one_pos m i (r.rate_eq i),e,n⟩

/-- All six species on the same solution, with the powers in SI units
computed from exactly the local densities entering the six source terms. -/
theorem Measurement.six (r : Measurement d) (p : ∀ i, 0 ≤ α i) :
    let f := fun t x z => Operation.restore r.cells t x z
    Six (Dilation.back (SI.light*Λ) ⁻¹' v.W) 1 v.a.p b.P f r.system.E r.system.B α ∧
    ReactionLaw.readings 1 v.a.p b.P f = r.input.powers := by
  intro f
  have D : ReactionLaw.distribution 1 r.cells = f := by
    funext t x z
    simp [ReactionLaw.distribution,ReactionLaw.population,Dilute.back,f]
  have U : Dilute.region 1 (Dilation.back (SI.light*Λ) ⁻¹' v.W) =
      Dilation.back (SI.light*Λ) ⁻¹' v.W := by
    ext x
    simp [Dilute.region,Dilute.back]
  have F (a : ℝ → Space → Space) : Dilute.field 1 a = a := by
    funext t x
    simp [Dilute.field,Dilute.back]
  have H (o : SI.Powers) : ReactionLaw.power 1 o = o := by
    have h (v : ℝ → Space → ℝ) : Dilute.channel 1 ((1:ℝ)⁻¹^2) v = v := by
      funext t x
      simp [Dilute.channel,Dilute.back]
    simp only [ReactionLaw.power,h]
  have e := r.equations p
  have m := ReactionLaw.readings_eq v.a.p b.P one_pos r.cells
  rw [D,U,F,F] at e
  rw [D,H] at m
  exact ⟨e,m⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
