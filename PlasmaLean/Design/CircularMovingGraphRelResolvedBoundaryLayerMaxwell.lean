/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerNear
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAffine

/-! # Control of the full forced Maxwell field on the inverse-rate time scale -/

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


/-- The launch self-field is subtracted before dividing by time squared. -/
def normalizedChange (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :=
  let A := field v d.width d.length
  (-2:ℝ) • ((t^2)⁻¹ • (forced A (fun s => -d.evolution.J s) t - A))

theorem normalized_estimate (d : BalancedPulse b W S w Λ L F hi rate)
    (ht : 0 < t) (h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖free (t-s) (s⁻¹ • (d.evolution.J s - current₀ d)) - B‖ ≤ K) :
    ‖normalizedChange d t - B‖ ≤ K := by
  have i := d.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d ht.le,sub_self] at a
  have j := retarded_estimate ht i h
  have y : ‖(-2:ℝ) • ((t^2)⁻¹ • forced 0
      (fun s => -d.evolution.J s - -current₀ d) t - (2:ℝ)⁻¹ • (-B))‖ ≤ K := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [smul_sub,smul_smul (-2:ℝ) (2⁻¹:ℝ),show (-2:ℝ)*2⁻¹ = -1 by norm_num,neg_one_smul,neg_neg] at y
  unfold normalizedChange
  dsimp only
  rwa [a]

theorem field_uniform (d₀ : BalancedPulse b W S w Λ L F hi rate) :
    ∃ K > (0:ℝ), ∀ δ > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3),
    Measurement d → ∀ t > (0:ℝ), (1+α 0+α 2)*t ≤ c →
      ‖normalizedChange d t - affine d₀ (α 0) (α 2)‖ ≤ K + δ*(α 0+α 2) := by
  obtain ⟨σ,j,K,p,a⟩ := current_uniform d₀
  refine ⟨K+‖intercept d₀‖,by positivity,?_⟩
  intro δ h
  obtain ⟨c,q,e⟩ := pulseSlope_near d₀.profile.data h
  refine ⟨min σ c,⟨lt_min j.1 q,(min_le_left ..).trans j.2⟩,?_⟩
  intro α hp d r t pt ht
  have i : t ≤ σ :=
    (le_mul_of_one_le_left pt.le ((le_add_of_nonneg_right (hp 0)).trans
      (le_add_of_nonneg_right (hp 2)))).trans (ht.trans (min_le_left ..))
  refine normalized_estimate d pt ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_right i) (a α hp d r),ae_restrict_mem measurableSet_Ioc] with s f w
  have g := e α hp t pt (ht.trans (min_le_right ..)) s w
  rw [pulseSlope_zero] at g
  rw [affine,← sub_sub]
  refine (norm_sub_le ..).trans ?_
  rw [add_right_comm K]
  apply add_le_add_left
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free (t-s) (pulseSlope d₀.profile.data α s)) _).trans
    (add_le_add ?_ g)
  rwa [← map_sub,(free _).norm_map]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
