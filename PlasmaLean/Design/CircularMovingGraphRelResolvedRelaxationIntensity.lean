/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationThreshold

/-! # Rates and a uniform bound for the self-field change -/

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

def intensity (α : Fin 6 → ℝ) := α 0 + α 2

def shares (α : Fin 6 → ℝ) (i : Fin 6) := α i / intensity α

theorem shares_pos (p : ∀ i, 0 ≤ α i) (i : Fin 6) : 0 ≤ shares α i :=
  div_nonneg (p i) (add_nonneg (p 0) (p 2))

theorem shares_sum (a : 0 < intensity α) : shares α 0 + shares α 2 = 1 := by
  rw [shares,shares,← add_div]
  exact div_self a.ne'

theorem secant_eq (a : 0 < intensity α) :
    secant l (shares α 0) (shares α 2) (intensity α*t) =
      (intensity α*t)⁻¹ • profile l (α 0*t) (α 2*t) := by
  have e (i : Fin 6) : intensity α*t * shares α i = α i*t := by
    rw [shares,mul_comm _ t, mul_assoc,mul_div_cancel₀ _ a.ne',mul_comm]
  rw [secant,e,e]

theorem velocity_le (r : Measurement dc) (ht : t ∈ Ioc (0:ℝ) 10) :
    ‖velocity dc t‖ ≤ linearBound b w Λ L := by
  rw [velocity,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),inv_mul_eq_div]
  exact (div_le_iff₀ ht.1).mpr (field_linear r (Ioc_subset_Icc_self ht))

theorem identity_visible : Visible (current₀ d) (ContinuousLinearMap.id ℝ MaxwellGroup.State) :=
  Visible.of_fiber le_rfl _ (ContinuousLinearMap.id ℝ Fiber)
    (fun _ => Eventually.of_forall fun _ => rfl) (current_nonzero d)

theorem profile_le (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    ‖profile d.profile.data x₁ x₂‖ ≤ ceiling d := by
  have h := profile_upper d (identity_visible d) (ContinuousLinearMap.norm_id_le) p q
  exact h.trans (mul_le_of_le_one_right (ceiling_pos d).le (min_le_left ..))

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
