/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationUniformEnergy

/-! # Uniform bounds on the positive exposure at loss of accuracy -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}
variable {m : ℝ → ℝ} {C j k U : ℝ}
open Sensor

theorem floor_peak (h : Visible (current₀ d) P) (a : 0 < j) (g : Sees d P j)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : x₁+x₂ = 1) :
    energyRate (j/2) ≤ peak d.profile.data P x₁ x₂ := by
  have w := profile_lower d h a g p q
  rw [k,min_self,mul_one] at w
  have i := secant_below d h p q (show 0 < x₁+x₂ by rw [k];exact zero_lt_one) zero_lt_one
  simp only [secant,inv_one,one_mul,one_smul] at i
  exact (energyRate_strict (half_pos a).le (w.trans_lt i)).le

theorem curve_bound (u : ‖P‖ ≤ 1) (p : 0 ≤ x₁) (q : 0 ≤ x₂) (r : 0 < s) :
    curve d.profile.data P x₁ x₂ s * s^2 ≤ energyRate (ceiling d) := by
  have m := (contraction u _).trans (profile_le d (mul_nonneg r.le p) (mul_nonneg r.le q))
  rw [curve,secant,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr r.le),
    energyRate,mul_assoc,← mul_pow,inv_mul_eq_div,div_mul_cancel₀ _ r.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) m 2) unit_pos.le

def cap (d : BalancedPulse b W S w Λ L F hi rate) (U η : ℝ) :=
  1 + energyRate (ceiling d) / ((1-η)*U)

theorem cap_pos (a : 0 < U) (b : η < 1) : 0 < cap d U η :=
  add_pos zero_lt_one (div_pos (energyRate_pos (ceiling_pos d)) (mul_pos (sub_pos.mpr b) a))

theorem threshold_bound (u : ‖P‖ ≤ 1) (p : 0 ≤ x₁) (q : 0 ≤ x₂)
    (a : 0 < U) (b : η < 1) (g : U ≤ peak d.profile.data P x₁ x₂)
    (w : Threshold d.profile.data P x₁ x₂ η z) :
    z ≤ cap d U η := by
  have e := curve_bound d u p q w.1
  rw [w.2] at e
  have m := sub_pos.mpr b
  have r : z^2 ≤ energyRate (ceiling d) / ((1-η)*U) := by
    rw [le_div_iff₀' (mul_pos m a)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g m.le) (sq_nonneg _)).trans e
  unfold cap
  nlinarith only [r,sq_nonneg (z-1/2)]

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
