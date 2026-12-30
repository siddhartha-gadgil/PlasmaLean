/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumFast
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumCube

/-! # The signed velocity integral of every fast species, without momentum gates -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

/-- Signed spatial average of the particle flux, before multiplication
by the constant species charge. -/
def flux (r : Measurement d) (i : Fin 6) (a : Space → ℝ) (E : Space) :=
  Relaxation.moment i a (fun p => ⟪Average.V (masses i) p,E⟫) r.cells

theorem velocity_eq (r : Measurement d) (i : Fin 6) (a : Space → ℝ) (E : Space) :
    Relaxation.moment i a (velocity L i E) r.cells = flux r i a E := by
  funext t
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (a z * ·)
  apply integral_congr_ae
  filter_upwards [species_ae (r.traces.support t z) i] with p k
  by_cases h : p ∈ closedBall (0:Space) L
  · have m : ‖p‖ ≤ |L|+1 := (mem_closedBall_zero_iff.mp h).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    have q : ‖p‖^2 ∈ closedBall (0:ℝ) (high L).rIn := by
      rw [mem_closedBall_zero_iff,Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) m 2
    rw [velocity,(high L).one_of_mem_closedBall q,one_mul]
  have u : r.cells t z (i,p) = 0 := k h
  rw [u,zero_mul,zero_mul]

theorem flux_cont (r : Measurement dc) (pos : ∀ j, 0 ≤ α j) (i : Fin 6) (E : Space)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ContinuousOn (flux r i a E) (Icc 0 10) := by
  rw [← velocity_eq]
  exact moment_cont r pos i ca ka ((velocity_smooth L i E).of_le (by simp))
    (velocity_compact L i E)

/-- Uniform suppression of the measured signed flux integrated to any
time in the pulse. No positive scattering floor is imposed. -/
theorem flux_suppression (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (i : Fin 6) (E : Space) (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ r : Measurement d,
    ∀ t ∈ Icc (0:ℝ) 10, α i * ‖∫ s in Ioc 0 t, flux r i a E s‖ ≤ B := by
  obtain ⟨B,p,f⟩ := (cube_image L i E).suppression d₀ r₀ i ca ka (cube_smooth L i E)
    (cube_compact L i E) (velocity_smooth L i E) (velocity_compact L i E)
  refine ⟨B,p,?_⟩
  intro α h d r t ht
  rw [← velocity_eq]
  exact f α h d r t ht

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
