/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumRay
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationStability

/-! # Relative error in the high-rate dipole profile -/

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


namespace Exposure
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


theorem rate_stability (q : 0 < η) :
    ∃ ε > (0:ℝ), ∀ m n : ℝ, 0 ≤ m → 0 < n → |m - n| ≤ ε*n →
      |energyRate m - energyRate n| ≤ η * energyRate n := by
  obtain ⟨ε,u,e⟩ := energy_close (mul_pos q (energyRate_pos zero_lt_one)) zero_lt_one
  refine ⟨ε,u,?_⟩
  intro m n i a g
  have h : |m/n - 1| ≤ ε := by
    rw [div_sub_one a.ne',abs_div,abs_of_pos a,div_le_iff₀ a]
    exact g
  have k := e (m/n) 1 (div_nonneg i a.le) zero_le_one le_rfl h
  have w := mul_le_mul_of_nonneg_right k (sq_nonneg n)
  rw [← abs_of_pos (pow_pos a 2),← abs_mul,abs_of_pos (pow_pos a 2),sub_mul,mul_assoc] at w
  rw [show energyRate (m/n) * n^2 = energyRate m by
    rw [energyRate,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_pos a 2).ne']; rfl,
    show energyRate 1 * n^2 = energyRate n by rw [energyRate,one_pow,mul_one];rfl] at w
  exact w

theorem uniform_stable (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (k : 0 < j) (q : 0 < η) :
    ∃ N > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G : ℝ},
      Readout d₀ d P Y G → Visible (current₀ d₀) P → Sees d₀ P j →
      Stable (perSquare Y) (energyRay d₀ α P) σ η := by
  obtain ⟨ε,u,e⟩ := rate_stability q
  obtain ⟨N,i,σ,l,b⟩ := relative_profile d₀ (mul_pos u (half_pos k))
  refine ⟨N,i,σ,l,?_⟩
  intro α p v d r H _ _ P Y G a y z t ht
  have x := b α p v d r t ht
  have w := (contraction a.bound _).trans x
  rw [map_sub,mul_assoc] at w
  have n := profile_lower d₀ y k z (mul_nonneg (p 0) ht.1.le) (mul_nonneg (p 2) ht.1.le)
  rw [← add_mul] at n
  have m : 0 < α 0 + α 2 := i.trans_le v
  rw [perSquare,a.energy t (Ioc_subset_Ioc_right (l.2.trans (by norm_num)) ht)]
  exact e _ _ (norm_nonneg _) ((mul_pos (half_pos k) (lt_min zero_lt_one
    (mul_pos m ht.1))).trans_le n) ((abs_norm_sub_norm_le ..).trans
      (w.trans (mul_le_mul_of_nonneg_left n u.le)))

theorem stable_joules (u : Stable (perSquare Y) (energyRay d₀ α P) σ η) :
    Stable Y (jouleRay d₀ α P) σ η := by
  intro t h
  have m := mul_le_mul_of_nonneg_right (u _ h) (sq_nonneg t)
  rw [← abs_of_pos (pow_pos h.1 2),← abs_mul,abs_of_pos (pow_pos h.1 2),
    sub_mul,perSquare,div_mul_cancel₀ _ (pow_pos h.1 2).ne',mul_assoc] at m
  exact m

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
