/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReciprocal

/-! # Exact desingularization of the two angular rates, including the collisionless case -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}

namespace Reciprocal

variable {a : Preparation} (Z : Zone a c 1) (s t : ℝ)


def dragSum (l : ℝ) :=
  s * dragD (calibrated Z) l + t * dragE (calibrated Z) l

def inertia (l : ℝ) :=
  let b := calibrated Z
  (s * (2*Layer.A b.E.law * moment b.D l) +
    t * (2*Layer.A b.D.law * moment b.E l)) / (b.moments l).determinant

theorem inertia_smooth : ContDiff ℝ ∞ (inertia Z s t) :=
  ((contDiff_const.mul (contDiff_const.mul (moment_smooth (calibrated Z).D))).add
    (contDiff_const.mul (contDiff_const.mul (moment_smooth (calibrated Z).E)))).div
      (calibrated Z).smooth_det (fun l => ((calibrated Z).moments l).invertible.ne')

theorem inertia_pos (hs : 0 ≤ s) (ht : 0 ≤ t) (r : 0 < s + t) (l : ℝ) :
    0 < inertia Z s t l := by
  let b := calibrated Z
  apply div_pos _ (b.moments l).invertible
  have d := mul_pos (mul_pos zero_lt_two b.E.A_pos) (moment_pos b.D (deuterium Z) l)
  have e := mul_pos (mul_pos zero_lt_two b.D.A_pos) (moment_pos b.E (electrons Z) l)
  rcases eq_or_lt_of_le hs with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hs d.le) (mul_pos (by linarith only [h,r]) e)
  exact add_pos_of_pos_of_nonneg (mul_pos h d) (mul_nonneg ht e.le)

theorem scaled (p : 0 < l) : l^3 * dragSum Z s t l = inertia Z s t l := by
  let b := calibrated Z
  have d := radial_scale b.D p
  have e := radial_scale b.E p
  change radialMultiplier b.D (masses 0) l = _ at d
  change radialMultiplier b.E (masses 2) l = _ at e
  change l^3 * (s * dragD b l + t * dragE b l) = _
  rw [dragD,dragE,d,e]
  change _ = (s * (2*(b.moments l).AE * moment b.D l) +
    t * (2*(b.moments l).AD * moment b.E l)) / (b.moments l).determinant
  have u := (b.moments l).invertible
  field_simp

theorem normalizer (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ (n : ℕ) (g : ℝ → ℝ) (κ : ℝ), ContDiff ℝ ∞ g ∧ (∀ l, 0 < g l) ∧
    ∀ l > (0:ℝ), l^n * g l * dragSum Z s t l = κ := by
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h | h
  · refine ⟨0,fun _ => 1,0,contDiff_const,fun _ => one_pos,?_⟩
    intro l _
    simp [dragSum,show s = 0 by linarith,show t = 0 by linarith]
  refine ⟨3,fun l => (inertia Z s t l)⁻¹,1,
    (inertia_smooth Z s t).inv (fun l => (inertia_pos Z s t hs ht h l).ne'),
    fun l => inv_pos.mpr (inertia_pos Z s t hs ht h l),?_⟩
  intro l p
  rw [mul_comm _ ((inertia Z s t l)⁻¹),mul_assoc,scaled Z s t p,
    inv_mul_cancel₀ (inertia_pos Z s t hs ht h l).ne']

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
