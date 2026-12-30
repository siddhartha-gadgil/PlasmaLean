/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveModify

/-! # Two projections of a rate-dependent polynomial trial -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {G : Species.Phase → ℝ}

def remove (G : Species.Phase → ℝ) (z : Species.Phase) :=
  if z.2.1 = 1 then 0 else G z

theorem remove_profile (g : Profile (fun _ => G)) : Profile (fun _ => remove G) := by
  have e : (fun _ => remove G) = replace (fun _ => G) 0 := by
    funext t z
    simp [replace,remove]
  rw [e]
  exact replace_profile g profile_zero

theorem remove_eq (h : a.Pair X Y) (f : a.rhs X Y = fun _ => G) :
    a.rhs (replace X 0) Y = fun _ => remove G := by
  funext s z
  rcases z with ⟨x,i,p⟩
  by_cases k : i = 1
  · subst i
    have j : (1:Fin 6) ∉ a.lost := a.keep 1 (by decide)
    simp [Rates.rhs,replace,remove,generator,h.off _ j,Bath.AngleTest.lap,Bath.AngleTest.curve,
      Function.comp_def]
  have v := congrFun (congrFun f s) (x,i,p)
  simpa only [Rates.rhs,generator,remove,replace,ite_eq_right k] using v

theorem replace_eq (h : a.Pair X Y) (f : a.rhs X Y = fun _ => G) (s : ℝ) :
    a.rhs (replace X G) Y s = G - generator (primary 1) (replace X G s) := by
  funext z
  rcases z with ⟨x,i,p⟩
  by_cases k : i = 1
  · subst i
    have j : (1:Fin 6) ∉ a.lost := a.keep 1 (by decide)
    simp [Rates.rhs,replace,primary,generator,h.off _ j,Bath.AngleTest.lap,
      Bath.AngleTest.curve,Function.comp_def,a.t]
  have v := congrFun (congrFun f s) (x,i,p)
  simpa only [Rates.rhs,generator,replace,ite_eq_right k,Pi.sub_apply,primary,zero_div,
    zero_mul,sub_zero] using v

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
