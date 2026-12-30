/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetResponse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBarrier

/-! # Weak lower semicontinuity against compact phase-space probes -/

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

def tested (f : ℕ → Species.Phase → ℝ) (g : Species.Phase → ℝ) :=
  ∀ φ : Species.Phase → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ y, f n y * φ y ∂Species.ν) atTop (𝓝 (∫ y, g y * φ y ∂Species.ν))

theorem complete_square (m : MemLp u₁ 2 Species.ν) (k : MemLp u₂ 2 Species.ν) :
    (∫ y, u₁ y ^ 2 ∂Species.ν) - (∫ y, (u₁ - u₂) y ^ 2 ∂Species.ν) =
      2 * (∫ y, u₁ y * u₂ y ∂Species.ν) - ∫ y, u₂ y ^ 2 ∂Species.ν := by
  have a : Integrable (fun z => u₁ z * u₂ z) Species.ν := m.integrable_mul k
  rw [← integral_sub m.integrable_sq (m.sub k).integrable_sq,← integral_const_mul,
    ← integral_sub (a.const_mul 2) k.integrable_sq]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.sub_apply]
  ring

theorem lower (i : MemLp u₁ 2 Species.ν) (p : 0 ≤ A₁)
    (b : ∀ᶠ n in atTop, Angular.Bound (u₄ n) A₁) (w : tested u₄ u₁) :
    Angular.Bound u₁ A₁ := by
  apply Angular.Bound.of_square i p
  by_contra! e
  let δ := Real.sqrt ((∫ y, u₁ y^2 ∂Species.ν) - A₁^2)/2
  have hp : 0 < δ := half_pos (Real.sqrt_pos.mpr (sub_pos.mpr e))
  let : Species.ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨φ,k,v,c,m⟩ := i.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr hp).ne'
  have j : (∫ y, (u₁ - φ) y ^ 2 ∂Species.ν) ≤ δ^2 :=
    (Angular.Bound.of_eLpNorm (i.sub m) v hp.le).integral
  have u := ((w φ c k).const_mul 2).sub_const (∫ y, φ y ^ 2 ∂Species.ν)
  have a : 2 * (∫ y, u₁ y * φ y ∂Species.ν) - (∫ y, φ y^2 ∂Species.ν) ≤ A₁^2 := by
    apply le_of_tendsto u
    filter_upwards [b] with n z
    rw [← complete_square z.mem m]
    exact (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)).trans z.integral
  rw [← complete_square i m] at a
  have d := Real.sq_sqrt (sub_pos.mpr e).le
  unfold δ at j
  linarith

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
