/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerElectric
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerProbe

/-! # Pass from a linear error to a relative error in the quadratic readings -/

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


theorem project_idempotent (A : MaxwellGroup.State) : project (project A) = project A := by
  apply Lp.ext
  filter_upwards [select.coeFn_compLpL (project A),select.coeFn_compLpL A] with x a b
  change project (project A) x = select (project A x) at a
  change project A x = select (A x) at b
  rw [a,b]
  exact select_electric (readE (A x))

theorem sq_relative {a b η : ℝ} (x : 0 ≤ a) (y : 0 ≤ b) (p : 0 < η) (q : η < 1)
    (e : |a-b| ≤ (η/4)*b) : |a^2-b^2| ≤ η*b^2 := by
  have f := mul_le_mul_of_nonneg_right (show η/4 ≤ 1 by linarith) y
  have k : a+b ≤ 3*b := by linarith only [(abs_le.mp e).2,f]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg x y)]
  exact (mul_le_mul k e (abs_nonneg _) (by positivity)).trans
    (by nlinarith only [mul_nonneg p.le (sq_nonneg b)])

theorem relative_transfer {m η : ℝ} (i : 0 < m) (p : 0 < η) (q : η < 1) :
    ∃ δ > (0:ℝ), ∀ R > (0:ℝ), ∀ a b y H t : ℝ, 0 ≤ a → 0 ≤ b → 0 < t →
      y/t^4 = pressureUnit * SI.light^3 / 8 * a^2 →
      H = pressureUnit * SI.light^3 * b^2 / 8 →
      m*R^2 ≤ H → |a-b| ≤ δ*R → |y - H*t^4| ≤ η*(H*t^4) := by
  let U := pressureUnit * SI.light^3 / 8
  have u : 0 < U := by unfold U; linarith only [unit_pos]
  refine ⟨η/4 * Real.sqrt (m/U),by positivity,?_⟩
  intro R r a b y H t a₀ b₀ h v k l z
  have w : H = U*b^2 := by unfold U; rw [k]; ring
  have c : Real.sqrt (m/U) * R ≤ b := by
    apply le_of_sq_le_sq _ b₀
    rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_iff₀ u,mul_comm (b^2)]
    exact l.trans_eq w
  have d := sq_relative a₀ b₀ p q (z.trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c (by positivity)))
  have g : y = U*a^2*t^4 := (div_eq_iff (pow_ne_zero _ h.ne')).mp v
  rw [g,w,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos u,abs_of_pos (pow_pos h _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d u.le)
    (pow_pos h 4).le).trans_eq ?_
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
