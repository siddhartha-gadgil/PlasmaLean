/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationUniformSecant

/-! # Uniform stability of the field and coefficient readings -/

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

theorem uniform_slope (p : 0 < δ) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, N ≤ intensity α →
      ‖normalizedSlope d α - tangent d.profile.data (shares α 0) (shares α 2)‖ ≤ δ := by
  refine ⟨‖intercept d‖ / δ + 1,by positivity,?_⟩
  intro α h
  have g : ‖intercept d‖ / δ ≤ intensity α := by linarith
  have a : 0 < intensity α := lt_of_lt_of_le (by positivity) h
  rw [normalizedSlope_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_div,
    abs_neg,abs_one,abs_of_pos (by positivity : 0 < 2*intensity α),one_div,inv_mul_eq_div,
    div_le_iff₀ (by positivity)]
  nlinarith only [(div_le_iff₀' p).mp g,mul_pos p a]

theorem energy_close {C : ℝ} (p : 0 < δ) (k : 0 < C) :
    ∃ ε > (0:ℝ), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ C → |a-b| ≤ ε →
      |energyRate a - energyRate b| ≤ δ := by
  let U := pressureUnit * SI.light^3 / 2
  have z : 0 < U := unit_pos
  refine ⟨min 1 (δ / (U*(2*C+1))),by positivity,?_⟩
  intro a b i j v h
  obtain ⟨r,l⟩ := le_min_iff.mp h
  have m : a+b ≤ 2*C+1 := by linarith only [(abs_le.mp r).2,v]
  rw [energyRate,energyRate,← mul_sub,sq_sub_sq,abs_mul,abs_of_pos unit_pos,
    abs_mul,abs_of_nonneg (add_nonneg i j),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m z.le)
    (abs_nonneg _)).trans ((le_div_iff₀' (by positivity : 0 < U*(2*C+1))).mp l)

theorem tangent_le (p : ∀ i, 0 ≤ α i) (a : 0 < intensity α) :
    ‖tangent d.profile.data (shares α 0) (shares α 2)‖ ≤ ceiling d := by
  have h := tangent_bound d (shares_pos p 0) (shares_pos p 2)
  rwa [shares_sum a,mul_one] at h

theorem secant_le (p : ∀ i, 0 ≤ α i) (a : 0 < intensity α) (u : 0 < s) :
    ‖secant d.profile.data (shares α 0) (shares α 2) s‖ ≤ ceiling d := by
  have e := secant_below d (identity_visible d) (shares_pos p 0) (shares_pos p 2)
    (by rw [shares_sum a]; exact zero_lt_one) u
  exact e.le.trans (tangent_le d p a)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
