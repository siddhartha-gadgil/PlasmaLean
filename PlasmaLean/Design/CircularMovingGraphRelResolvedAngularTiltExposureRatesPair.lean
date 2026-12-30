/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRates

/-! # Linearity of the two coupled trial equations -/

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


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

variable {a} {U V : ℝ → Species.Phase → ℝ}

theorem Pair.add (h : a.Pair X Y) (k : a.Pair U V) : a.Pair (X+U) (Y+V) := by
  refine ⟨h.lead.add k.lead,h.aux.add k.aux,?_,?_⟩
  · intro i j s x p p' e
    simp only [Pi.add_apply,h.radial i j s x p p' e,k.radial i j s x p p' e]
  intro i j s x p
  simp only [Pi.add_apply,h.off i j,k.off i j,add_zero]

theorem rhs_add (h : a.Pair X Y) (k : a.Pair U V) :
    a.rhs (X+U) (Y+V) = a.rhs X Y + a.rhs U V := by
  funext s z
  simp only [rhs,Pi.add_apply,generator]
  rw [deriv_fun_add ((h.lead.time z).differentiable (by simp) s)
    ((k.lead.time z).differentiable (by simp) s),
    lap_add' (h.lead.fiber s z.1 z.2.1) (k.lead.fiber s z.1 z.2.1),
    lap_add' (h.aux.fiber s z.1 z.2.1) (k.aux.fiber s z.1 z.2.1)]
  ring

def Attain (a : Rates) (G : ℝ → Species.Phase → ℝ) : Prop :=
  Profile G ∧ ∃ X Y, a.Pair X Y ∧ a.rhs X Y = G

theorem attain_zero (a : Rates) : a.Attain 0 := by
  refine ⟨profile_zero,0,0,⟨⟨profile_zero,fun _ => rfl⟩,profile_zero,
    fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩,?_⟩
  funext s z
  simp [rhs,generator,Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]

theorem Attain.add (h : a.Attain X) (k : a.Attain Y) : a.Attain (X + Y) := by
  obtain ⟨x,F,G,b,rfl⟩ := h
  obtain ⟨y,H,J,z,rfl⟩ := k
  exact ⟨x.add y,F+H,G+J,b.add z,rhs_add b z⟩

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
