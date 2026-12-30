/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseLift

/-! # Extending the polynomial approximation to a global test with fixed support -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace PolynomialPackets


variable {G : Species.Phase → ℝ} {K : Set Species.Phase}

theorem extend (h : Radial (fun _ => G)) (o : ∀ z, z ∉ K → G z = 0)
    (g : C(K,ℝ)) (l : g ∈ span K) :
    ∃ X, Flexible (fun _ => X) ∧ (∀ z : K, X z.val = G z.val * g z) ∧
      ∀ z, z ∉ K → X z = 0 := by
  induction l using Submodule.span_induction with
  | mem y e =>
    obtain ⟨a,b,n,rfl⟩ := e
    refine ⟨_,flexible_power h a b n,fun _ => rfl,?_⟩
    intro z k
    rw [o z k,zero_mul]
  | zero =>
    refine ⟨0,flexible_zero,?_,fun _ _ => rfl⟩
    intro z
    simp
  | add _ _ _ _ m n =>
    obtain ⟨X,l,a,f⟩ := m
    obtain ⟨Y,t,b,g⟩ := n
    refine ⟨X+Y,flex_sum l t,?_,?_⟩
    · intro z
      simp only [Pi.add_apply,a z,b z,add_apply,mul_add]
    intro z k
    simp only [Pi.add_apply,f z k,g z k,add_zero]
  | smul r _ _ m =>
    obtain ⟨X,l,a,f⟩ := m
    refine ⟨r • X,flex_smul l r,?_,?_⟩
    · intro z
      rw [Pi.smul_apply,a z,smul_apply,smul_eq_mul,smul_eq_mul]
      ring
    intro z k
    rw [Pi.smul_apply,f z k,smul_zero]

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
