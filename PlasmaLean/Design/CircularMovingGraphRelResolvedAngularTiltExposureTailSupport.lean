/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailCommute

/-! # Support of the tritium change and its magnetic transport -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem Input.outside {f : Species.Phase → ℝ} (h : Input L f)
    {z : Species.Phase} (k : ¬ ‖z.2.2‖ ≤ L) :
    f z = 0 ∧ transport d f z = 0 := by
  have i : IsClosed {z : Species.Phase | ‖z.2.2‖ ≤ L} :=
    isClosed_le continuous_snd.snd.norm continuous_const
  have a (y : Species.Phase) (v : ¬ ‖y.2.2‖ ≤ L) : f y = 0 :=
    Classical.byContradiction fun p => v (h.cap y p)
  refine ⟨a _ k,?_⟩
  rw [transport,advect,derivative_outside i a k]
  rfl

theorem tritium_only (z : Species.Phase) (g : ¬(z.2.1 = 1 ∧ 0 < ‖z.2.2‖ ∧ ‖z.2.2‖ ≤ L)) :
    orbit d 0 z = resting d z ∧
      transport d (orbit d 0) z = transport d (resting d) z := by
  by_cases n : z.2.1 = 1
  · by_cases m : z.2.2 = 0
    · rcases z with ⟨x₀,i,p⟩
      change i = 1 at n
      change p = 0 at m
      subst i p
      constructor
      · rw [orbit_zero]
        simp [resting,piece,Angular.part,Angular.mean,Angular.cross,odd,average_at_zero]
      simp [transport,advect,Angular.drift,Average.V,Fields.cross]
      rw [show ((0,0) : Space × Space) = 0 by rfl,map_zero,map_zero]
    have v : ¬ ‖z.2.2‖ ≤ L := fun t => g ⟨n,norm_pos_iff.mpr m,t⟩
    obtain ⟨h,k⟩ := Input.outside d (orbit_input d le_rfl) v
    obtain ⟨a,b⟩ := Input.outside d (resting_input d) v
    exact ⟨h.trans a.symm,k.trans b.symm⟩

  rw [orbit_zero]
  refine ⟨by rw [resting,ite_eq_right n],?_⟩
  have j : Angular.slot (resting d) z.2.1 =
      Angular.slot (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) z.2.1 := by
    funext y
    simp only [Angular.slot,resting,ite_eq_right n]
  rw [transport,transport,advect,advect,Angular.derivative,Angular.derivative,j]

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
