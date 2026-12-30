/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationIntensity

/-! # Uniform field approximation on the entire pulse -/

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

/-- A uniform approximation across the entire pulse, after dividing the
field increment by the active strength and the square of the time. -/
theorem uniform_secant (p : 0 < δ) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement dc →
    ∀ t ∈ Ioc (0:ℝ) 10,
      ‖(intensity α*t)⁻¹ • velocity dc t -
        secant d.profile.data (shares α 0) (shares α 2) (intensity α*t)‖ ≤ δ := by
  obtain ⟨N,o,σ,i,j⟩ := relative_profile d p
  refine ⟨max N ((linearBound b w Λ L + ceiling d) / (δ*σ)),
    lt_of_lt_of_le o (le_max_left ..),?_⟩
  intro α a h y r t b₀
  obtain ⟨f,g⟩ := max_le_iff.mp h
  have n := lt_of_lt_of_le o f
  have u := mul_pos n b₀.1
  rw [secant_eq _ n,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr u.le),
    inv_mul_eq_div,div_le_iff₀ u]
  rcases le_total t σ with l|l
  · exact (j α a f y r t ⟨b₀.1,l⟩).trans (mul_le_mul_of_nonneg_left (min_le_right ..) p.le)
  refine (norm_sub_le ..).trans ((add_le_add (velocity_le r b₀)
    (profile_le d (mul_nonneg (a 0) b₀.1.le) (mul_nonneg (a 2) b₀.1.le))).trans ?_)
  rw [mul_left_comm]
  exact ((div_le_iff₀ (mul_pos p i.1)).mp g).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l p.le) n.le)

def normalizedSlope (d : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ) :=
  (-1 / (2 * intensity α)) • affine d (α 0) (α 2)

theorem normalizedSlope_eq (α : Fin 6 → ℝ) :
    normalizedSlope d α = tangent d.profile.data (shares α 0) (shares α 2) +
      (-1 / (2 * intensity α)) • intercept d := by
  simp only [normalizedSlope,affine,smul_add,tangent,shares,slope,smul_neg,smul_smul,
    ← neg_smul]
  congr 3 <;> ring

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
