/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLocal

/-! # Strict increase, saturation and decrease of slope for angular relaxation -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

theorem lost_strict (h : s < t) {r : ℝ} (p : 0 < r) : lost s r < lost t r := by
  unfold lost
  apply sub_lt_sub_left
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos (by positivity)))

theorem lost_gap (s r : ℝ) : lost s r < 1 := sub_lt_self _ (Real.exp_pos _)

theorem lost_ratio {z r : ℝ} (x : 0 < z) (p : 0 < r) (q : 0 < s) (h : s < t) :
    t⁻¹ * lost (t*z) r < s⁻¹ * lost (s*z) r := by
  have u := q.trans h
  have a : 0 < s/t := div_pos q u
  have b : 0 < 1-s/t := sub_pos.mpr ((div_lt_one u).mpr h)
  have n : -(2/r^3)*(t*z) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have w := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) n a b (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one,
    show s/t * (-(2/r^3)*(t*z)) = -(2/r^3)*(s*z) by field_simp] at w
  have k : s/t * lost (t*z) r < lost (s*z) r := by
    unfold lost
    linarith only [w]
  convert mul_lt_mul_of_pos_left k (inv_pos.mpr q) using 1
  field_simp

theorem current_scale {f : Species.Phase → ℝ} (m : MemLp f 2 Species.ν) (q R s : ℝ) :
    toCurrent q R (s • f) = s • toCurrent q R f := by
  apply Lp.ext
  filter_upwards [toCurrent_eq q R (m.const_smul s),toCurrent_eq q R m,
    Lp.coeFn_smul s (toCurrent q R f)] with z a b e
  rw [a,e,Pi.smul_apply,b,currentPart,currentPart,← integral_smul]
  simp only [Pi.smul_apply,smul_eq_mul,smul_smul]

theorem radial_compare (d : BalancedPulse b W S w Λ L F hi rate) (r : i = 0 ∨ i = 2)
    {f g : ℝ → ℝ}
    (m : MemLp (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) 2 Species.ν)
    (n : MemLp (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i g) 2 Species.ν)
    (k : ∀ y > 0, t*g y < s*f y) :
    Forward (current₀ d)
      (s • toCurrent (chargeUnit ε) b.Rₘ (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i f) -
       t • toCurrent (chargeUnit ε) b.Rₘ (radial x (chargeUnit ε) (J.state w Λ (S (w/Λ))) i g)) := by
  have e {a : Preparation} (Z : Zone a c 1) (q : ℝ) (Y : Data) :
      s • radial Z q Y i f - t • radial Z q Y i g =
        radial Z q Y i (fun y => s*f y - t*g y) := by
    funext z
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,radial]
    ring
  rw [← current_scale m,← current_scale n,subtract _ _ (m.const_smul s) (n.const_smul t),
    add_sub_cancel_left,e]
  apply radial_forward d r (fun y p => sub_pos.mpr (k y p))
  rw [← e]
  exact (m.const_smul s).sub (n.const_smul t)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
