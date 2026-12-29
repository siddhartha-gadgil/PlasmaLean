/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLower

/-! # Passing the centered quotients through a weak slice limit -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}

theorem pair_shift {φ : Species.Phase → ℝ} (i : MemLp u₁ 2 Species.ν) (j : MemLp u₂ 2 Species.ν)
    (k : MemLp u₃ 2 Species.ν) (l : MemLp φ 2 Species.ν) (t : ℝ) :
    (∫ y, (t • (u₁ - u₂) - u₃) y * φ y ∂Species.ν) =
      t * ((∫ y, u₁ y * φ y ∂Species.ν) - (∫ y, u₂ y * φ y ∂Species.ν)) -
        ∫ y, u₃ y * φ y ∂Species.ν := by
  have a : Integrable (fun z => u₁ z * φ z) Species.ν := i.integrable_mul l
  have b : Integrable (fun z => u₂ z * φ z) Species.ν := j.integrable_mul l
  have c : Integrable (fun z => u₃ z * φ z) Species.ν := k.integrable_mul l
  have d : Integrable (fun z => u₁ z * φ z - u₂ z * φ z) Species.ν := a.sub b
  rw [← integral_sub a b,← integral_const_mul,← integral_sub (d.const_mul t) c]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem lower_quotient (i : MemLp u₁ 2 Species.ν) (j : MemLp u₂ 2 Species.ν)
    (k : MemLp u₃ 2 Species.ν) (l : ∀ᶠ n in atTop, MemLp (u₄ n) 2 Species.ν)
    (w : tested u₄ u₁) (p : 0 ≤ A₁)
    (b : ∀ᶠ n in atTop, Angular.Bound (t • (u₄ n - u₂) - u₃) A₁) :
    Angular.Bound (t • (u₁ - u₂) - u₃) A₁ := by
  apply lower (((i.sub j).const_smul _).sub k) p b
  intro φ c h
  have m : MemLp φ 2 Species.ν := c.memLp_of_hasCompactSupport h
  rw [pair_shift i j k m]
  refine ((((w φ c h).sub_const _).const_mul t).sub_const _).congr' ?_
  filter_upwards [l] with n a
  exact (pair_shift a j k m t).symm

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
