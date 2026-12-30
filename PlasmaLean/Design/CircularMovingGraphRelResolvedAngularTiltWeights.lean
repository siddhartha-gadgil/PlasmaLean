/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltEstimate

/-! # Meridian weights control endpoint integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real

def rescaled (y : ℕ → ℝ → ℝ → ℝ) (r : ℝ) (j k n : ℕ) (t z : ℝ) :=
  r^n * exp t * jet y j k n t z

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

theorem Chain.rescaled_z (c : Chain y) (r : ℝ) (j k n : ℕ) (t z : ℝ) :
    HasDerivAt (rescaled y r j k n t) (rescaled y r j (k+1) n t z) z := by
  unfold rescaled
  rw [jet_space]
  exact ((c.regular j k n).spaceDeriv t z).const_mul _

theorem Chain.rescaled_cont (c : Chain y) (r : ℝ) (j k n : ℕ) (t : ℝ) :
    Continuous (rescaled y r j k n t) :=
  continuous_iff_continuousAt.mpr (fun z => (c.rescaled_z r j k n t z).continuousAt)

theorem weighted_rescaled (y : ℕ → ℝ → ℝ → ℝ) (r : ℝ) (j k n : ℕ) (t : ℝ)
    {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (q : ℕ) (hq : k+1 ≤ 2*q) :
    (1-z^2)^q * |rescaled y r j k n t z| ≤
      1 + r^(2*n) * square k (jet y j k n) t z := by
  have u : 0 ≤ 1-z^2 := by nlinarith [hz.1,hz.2]
  have m : ((1-z^2)^q)^2 ≤ weight k z := by
    rw [← pow_mul,mul_comm q]
    exact pow_le_pow_of_le_one u (by nlinarith) hq
  have e (x : ℝ) : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1)]
  apply (e _).trans
  apply add_le_add_right
  rw [mul_pow,sq_abs]
  apply (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans
  unfold rescaled square
  rw [two_mul t,exp_add,mul_comm 2 n,pow_mul]
  exact le_of_eq (by ring)

theorem Chain.weighted (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ)
    (q : ℕ) (hq : k+1 ≤ 2*q) :
    ∃ C ≥ (0:ℝ), ∀ n t, 0 ≤ t →
      (∫ z in (-1:ℝ)..1, (1-z^2)^q * |rescaled y r j k n t z|) ≤ C := by
  obtain ⟨C,a,h⟩ := c.squares p j k
  refine ⟨2+C,by positivity,fun n t u => ?_⟩
  have d := (at_time (square_cont (c.regular j k n).smooth.continuous k) t).const_mul
    (r^(2*n))
  have b := c.rescaled_cont r j k n t
  calc
    _ ≤ ∫ z in (-1:ℝ)..1, 1 + r^(2*n) * square k (jet y j k n) t z :=
      intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_const.sub (continuous_id'.pow 2)).pow q).mul b.abs |>.intervalIntegrable _ _)
        ((continuous_const.add d).intervalIntegrable _ _)
        (fun _ hz => weighted_rescaled y r j k n t hz q hq)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (d.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
      exact add_le_add (by norm_num) (h n t u)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
