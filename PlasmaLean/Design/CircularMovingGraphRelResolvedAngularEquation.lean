/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCylinder

/-! # The angular equation of the smooth reference profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}

variable {a : Preparation} {c q R C K : ℝ} {Ω : Set Space}
  {x : Zone a c 1} {D : Data}
  (l : SpatialLaunch x q R C K Ω D)

local notation "Phase₀" => Flight.Species.Phase
local notation "m₀" => Flight.Species.ν

variable {ν : Fin 6 → ℝ → ℝ}
  (m : ∀ i, Measurable (ν i)) (n : ∀ i, ∀ r : ℝ, 0 ≤ r → 0 ≤ ν i r)


/-- Pointwise generator of the same six rotations as the approximating run. -/
def jump (ν : Fin 6 → ℝ → ℝ) (γ : ℝ) (F : Phase₀ → ℝ) (z : Phase₀) :=
  Bath.AngleTest.operator (fun p => F (z.1,z.2.1,p)) z.2.2 (ν z.2.1 ‖z.2.2‖) γ

/-- Limiting time derivative. At launch it need not be square integrable. -/
def speed (x : Zone a c 1) (q : ℝ) (D : Data) (ν : Fin 6 → ℝ → ℝ) (s : ℝ) :=
  weighted x q D fun k i r => Real.exp (-(level k*ν i r)*s) * (-(level k*ν i r))

theorem speed_ode (x : Zone a c 1) (q : ℝ) (D : Data)
    (ν : Fin 6 → ℝ → ℝ) (s : ℝ) (z : Phase₀) :
    HasDerivAt (fun t => angular x q D ν t z) (speed x q D ν s z) s := by
  unfold angular limitTrace evolve speed weighted
  apply HasDerivAt.fun_sum
  intro k _
  let a := level k * ν z.2.1 ‖z.2.2‖
  simpa only [mul_one,id_eq,piece,a] using
    ((((hasDerivAt_id' s).const_mul (-a)).exp).mul_const
      (piece x q D k z.2.1 z.1 z.2.2))

theorem angular_jump (x : Zone a c 1) (q : ℝ) (D : Data)
    (ν : Fin 6 → ℝ → ℝ) (γ s : ℝ) :
    jump ν γ (angular x q D ν s) =
      weighted x q D fun k i r => Real.exp (-(level k*ν i r)*s) * (-rate k (ν i r) γ) := by
  funext z
  let f (p : Space) := launch x q D (z.1,z.2.1,p)
  let V (k : Mode) (r : ℝ) := level k*ν z.2.1 r
  let θ := angularStep (ν z.2.1 ‖z.2.2‖) γ
  change (average θ (evolve f V s) z.2.2 - evolve f V s z.2.2)/γ = _
  rw [average_evolve (launch_split x q D z.1 z.2.1),evolve,
    ← Finset.sum_sub_distrib,Finset.sum_div]
  unfold weighted
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [f,V,θ,rate,piece]
  ring

def errorCoeff (k : Mode) (u γ s : ℝ) :=
  Real.exp (-(level k*u)*s) * (level k*u - rate k u γ)

theorem mismatch (x : Zone a c 1) (q : ℝ) (D : Data)
    (ν : Fin 6 → ℝ → ℝ) (γ s : ℝ) :
    jump ν γ (angular x q D ν s) - speed x q D ν s =
      weighted x q D fun k i r => errorCoeff k (ν i r) γ s := by
  rw [angular_jump]
  funext z
  simp only [Pi.sub_apply,speed,weighted,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [errorCoeff]
  ring

theorem speed_weight {u ε s : ℝ} (a : 0 ≤ u) (p : 0 < ε) (g : ε ≤ s) :
    Real.exp (-u*s) * u ≤ ε⁻¹ := by
  have e : Real.exp (-u*s) ≤ Real.exp (-u*ε) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left g (neg_nonpos.mpr a))
  refine (mul_le_mul_of_nonneg_right e a).trans ?_
  rw [← one_div,le_div_iff₀ p,neg_mul]
  exact (show Real.exp (-(u*ε)) * u * ε = u*ε*Real.exp (-(u*ε)) by ring).trans_le
    (exp_absorb _)

theorem errorCoeff_decreasing (k : Mode) {u γ ε s : ℝ} (a : 0 ≤ u) (p : 0 < γ)
    (g : ε ≤ s) : |errorCoeff k u γ s| ≤ errorCoeff k u γ ε := by
  have i := sub_nonneg.mpr (rate_bound k a p)
  have n := mul_nonneg (level_nonneg k) a
  rw [errorCoeff,errorCoeff,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le i)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left g (neg_nonpos.mpr n))) i

theorem errorCoeff_bound (k : Mode) {u γ ε : ℝ} (a : 0 ≤ u) (p : 0 ≤ γ)
    (e : 0 < ε) : errorCoeff k u γ ε ≤ ε⁻¹ :=
  (mul_le_mul_of_nonneg_left (sub_le_self _ (rate_nonneg k _ p)) (Real.exp_pos _).le).trans
    (speed_weight (mul_nonneg (level_nonneg k) a) e le_rfl)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
