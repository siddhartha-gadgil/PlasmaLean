/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMovement
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureAngular

/-! # Time scaling of the true orbit and its angular corrector -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

def moving (_d : BalancedPulse b W S w Λ L F hi rate) (y : ℝ) :=
  angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (clock y)

def speedAt (_d : BalancedPulse b W S w Λ L F hi rate) (y : ℝ) :=
  speed x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (clock y)

theorem moving_eq (y s : ℝ) : moving d₀ y s = orbit d₀ (y*s) := by
  funext z
  rcases z with ⟨x,i,p⟩
  rw [moving,angular_formula,orbit,angular_formula,clock,primary_mul y]
  ring_nf

def corrected (y : ℝ) (X : ℝ → Species.Phase → ℝ) (s : ℝ) :=
  moving d₀ y s + y⁻¹ • X (y*s)

def witness (y : ℝ) (X : ℝ → Species.Phase → ℝ) (γ : ℝ) :=
  testShift (corrected d₀ y X) 0 γ

theorem witness_eval (p : 0 < γ) (u : s ∈ Icc (0:ℝ) 1) :
    eval (witness d₀ y X γ) s = corrected d₀ y X (s+γ) := by
  rw [witness,shift_eval _ _ p u,smul_zero,add_zero]

theorem test_zero : TestProfile (0 : Species.Phase → ℝ) :=
  ⟨fun _ => contDiff_const,HasCompactSupport.zero⟩

theorem witness_smooth (h : Profile X) (p : 0 < γ) (u : 0 ≤ y) (i : Fin 6) :
    ContDiff ℝ 1 (witness d₀ y X γ i) := by
  refine shift_smooth test_zero p (fun s e j z => ?_) i
  exact (angular_joint d₀.profile.data (primary_pos u) e j z).add
    (contDiffAt_const (c:=y⁻¹) |>.mul (((h.smooth j).comp
      (show ContDiff ℝ ∞ (fun v : ℝ × Space × Space => (y*v.1,v.2)) by fun_prop)).of_le
        (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)

theorem witness_compact (h : Profile X) (p : 0 < γ) (i : Fin 6) :
    HasCompactSupport (witness d₀ y X γ i) := by
  obtain ⟨R,_,a⟩ := h.cylinder
  obtain ⟨A,_,b'⟩ := angular_cylinder d₀.profile.data
  refine shift_compact test_zero p ((cylinder_compact A b.Rₘ).union (cylinder_compact R R))
    (fun s z e => ?_) i
  rw [corrected,Pi.add_apply,Pi.smul_apply,moving,(b' _ _ _ (fun k => e (Or.inl k))).1,
    (a _ _ (fun k => e (Or.inr k))).1,smul_zero,zero_add]


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
