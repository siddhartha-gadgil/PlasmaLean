/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureData

/-! # The tritium orbit is a radial interpolation to its scalar part -/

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

theorem primary_nonneg (i : Fin 6) : 0 ≤ primary 1 i := by
  unfold primary
  split <;> norm_num

theorem orbit_zero :
    orbit d 0 = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) :=
  angular_zero _ _ _ _

theorem orbit_eq (s : ℝ) (z : Species.Phase) :
    orbit d s z = resting d z + Real.exp (-(6/‖z.2.2‖^3)*s) *
      (orbit d 0 z - resting d z) := by
  rcases z with ⟨x₀,i,p⟩
  by_cases h : i = 1
  · subst i
    simp only [orbit,resting,ite_true,angular_formula,
      dipole_rest _ _ _ _ _ (by decide : (1:Fin 6) ≠ 0) (by decide),
      primary,one_div,mul_zero,Real.exp_zero]
    rw [div_eq_mul_inv]
    ring
  have e : orbit d s (x₀,i,p) = orbit d 0 (x₀,i,p) := by
    simp [orbit,angular_formula,primary,h]
  rw [e,orbit_zero,resting,ite_eq_right (show (x₀,i,p).2.1 ≠ 1 from h),sub_self,mul_zero,add_zero]

theorem orbit_mem (p : ℝ≥0∞) (h : 0 ≤ s) :
    MemLp (orbit d s) p Species.ν :=
  angular_memLp d.profile.data (fun _ => by fun_prop)
    (fun i _ j => div_nonneg (primary_nonneg i) (by positivity)) p h

theorem orbit_test (h : 0 ≤ s) : TestProfile (orbit d s) := by
  rcases h.eq_or_lt with e|e
  · rw [← e,orbit_zero]
    exact launch_test d.profile.data
  exact angular_test d.profile.data primary_nonneg e

theorem resting_test : TestProfile (resting d) := by
  constructor
  · intro i
    change ContDiff ℝ 1 (fun y : Space × Space => resting d (y.1,i,y.2))
    by_cases q : i = 1
    · subst i
      simp only [resting,ite_true]
      exact (piece_smooth d.profile.data .scalar 1).of_le (by simp)
    simp only [resting,ite_eq_right q]
    exact (launch_test d.profile.data).smooth i
  obtain ⟨A,_,h⟩ := piece_ball d.profile.data
  refine HasCompactSupport.intro (cylinder_compact A b.Rₘ) ?_
  rintro ⟨z,i,p⟩ m
  have y (k : Mode) : piece x (chargeUnit ε) (J.state w Λ (S (w/Λ))) k i z p = 0 := by
    by_contra e
    exact m ⟨mem_closedBall_zero_iff.mpr (h k i z p e).1,trivial,
      mem_closedBall_zero_iff.mpr (h k i z p e).2⟩
  by_cases w' : i = 1
  · subst i
    exact y .scalar
  rw [resting,ite_eq_right (show (z,i,p).2.1 ≠ 1 from w'),← orbit_zero d,orbit,angular_formula]
  simp [y]

theorem resting_mem (p : ℝ≥0∞) : MemLp (resting d) p Species.ν :=
  (resting_test d).continuous.memLp_of_hasCompactSupport (resting_test d).compact

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
