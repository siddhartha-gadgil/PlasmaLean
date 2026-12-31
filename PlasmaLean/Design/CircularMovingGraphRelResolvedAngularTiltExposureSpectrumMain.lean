/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumDipole

/-! # A uniform all-species expansion at actual exposure -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

/-- The correct scale for a twice time-normalized increment. The linear
strength `α 0 + α 2` saturates at `1/t` when a species has fully relaxed. -/
def scale (α : Fin 6 → ℝ) (t : ℝ) := max 1 (min (α 0 + α 2) t⁻¹)

theorem scale_one (α : Fin 6 → ℝ) (t : ℝ) : 1 ≤ scale α t := le_max_left ..

/-- The first two terms are the dipole deficits of the two current
carriers. The remaining term is the triangular average of the source
propagated under all six angular clocks from the evolving launch. -/
def model (α : Fin 6 → ℝ) (t : ℝ) :=
  (atTime α t).signal d₀ + dipoles d₀ α t

theorem large (p : 0 < δ) :
    ∃ R > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → R ≤ α 0+α 2 →
    ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ, ‖normalizedChange d t - model d₀ α t‖ ≤ δ * scale α t := by
  obtain ⟨B,i,k⟩ := signal_bounded d₀
  obtain ⟨R,j,σ,l,h⟩ := Relaxation.relative_profile d₀ (show 0 < δ/4 by positivity)
  refine ⟨max R (B/(δ/2)),j.trans_le (le_max_left ..),
    min σ (δ/2/B),⟨lt_min l.1 (by positivity),(min_le_left ..).trans l.2⟩,?_⟩
  intro α a v d r t u
  obtain ⟨q,m⟩ := max_le_iff.mp v
  have p₀ := u.1
  have o : min 1 ((α 0+α 2)*t) ≤ scale α t*t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) p₀.le)
    rw [min_mul_of_nonneg _ _ p₀.le,inv_mul_cancel₀ p₀.ne',min_comm]
  have c : B ≤ δ/2 * scale α t := by
    apply (div_le_iff₀' (half_pos p)).mp
    refine le_trans (le_min m ?_) (le_max_right ..)
    rw [div_le_iff₀ (half_pos p),mul_comm,← div_eq_mul_inv,le_div_iff₀ p₀,mul_comm]
    exact (le_div_iff₀ i).mp (u.2.trans (min_le_right ..))
  have g := h α a q d r t (Ioc_subset_Ioc_right (min_le_left ..) u)
  have e : ‖normalizedChange d t - dipoles d₀ α t‖ ≤ δ/2 * scale α t := by
    rw [normalized_velocity,dipoles,← smul_sub,← smul_sub,norm_smul,norm_smul,
      Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),
      Real.norm_of_nonneg (inv_nonneg.mpr p₀.le)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (g.trans (mul_le_mul_of_nonneg_left o (by positivity))) (inv_nonneg.mpr p₀.le))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    field_simp
    ring
  rw [model,add_comm,← sub_sub]
  exact (norm_sub_le ..).trans ((add_le_add e ((k _).trans c)).trans_eq
    (by rw [← add_mul,add_halves]))

/-- A single approximation, simultaneously for all six nonnegative rates,
all admissible measured solutions on the selected matched device, and all
positive times up to a fixed threshold. No rate ratio enters the threshold. -/
theorem all_rates (p : 0 < δ) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t ∈ Ioc (0:ℝ) σ, ‖normalizedChange d t - model d₀ α t‖ ≤ δ * scale α t := by
  obtain ⟨R,u,σ,l,k⟩ := large d₀ p
  obtain ⟨r,o,j⟩ := bounded d₀ R (half_pos p)
  obtain ⟨s,q,g⟩ := small_active d₀ u (half_pos p)
  refine ⟨min σ (min r s),⟨lt_min l.1 (lt_min o.1 q),(min_le_left ..).trans l.2⟩,?_⟩
  intro α a d m t h
  rcases le_total R (α 0+α 2) with e|e
  · exact k α a e d m t (Ioc_subset_Ioc_right (min_le_left ..) h)
  have b := (le_add_of_nonneg_right (a 2)).trans e
  have f := (le_add_of_nonneg_left (a 0)).trans e
  have v := Ioc_subset_Ioc_right (min_le_right ..) h
  have z := j α a b f d m t (Ioc_subset_Ioc_right (min_le_left ..) v)
  have w := g α a b f t (Ioc_subset_Ioc_right (min_le_right ..) v)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add z ?_).trans
    ((add_halves δ).le.trans (le_mul_of_one_le_right p.le (scale_one ..))))
  rw [model,add_sub_add_left_eq_sub,norm_sub_rev]
  exact w

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
