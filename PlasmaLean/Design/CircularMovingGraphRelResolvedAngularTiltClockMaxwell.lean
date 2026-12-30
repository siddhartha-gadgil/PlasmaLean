/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerElectric

/-! # A uniform small-time Maxwell expansion for all nonnegative rates -/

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


theorem field_six (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < δ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t > (0:ℝ), Angular.six α * t ≤ c →
      ‖normalizedChange d t - affine d₀ (α 0) (α 2)‖ ≤ δ * (1+α 0+α 2) := by
  obtain ⟨σ,j,a⟩ := current_six d₀ (half_pos p)
  obtain ⟨c,q,e⟩ := pulseSlope_near d₀.profile.data p
  obtain ⟨u,y,k⟩ := near_right
    ((free_cont (intercept d₀)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (half_pos p)
  refine ⟨min σ (min c u),⟨lt_min j.1 (lt_min q y),(min_le_left ..).trans j.2⟩,?_⟩
  intro α hp d r t pt ht
  have x := zero_le_one.trans (six_one hp)
  have b := le_mul_of_one_le_left pt.le (six_one hp)
  obtain ⟨i,m,w⟩ := by simpa only [le_min_iff] using ht
  have sub : Ioc (0:ℝ) t ⊆ Ioc 0 10 :=
    Ioc_subset_Ioc_right (b.trans (i.trans (j.2.trans (by norm_num))))
  refine normalized_estimate d pt ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (a α hp d r),
    ae_restrict_mem measurableSet_Ioc] with s f hs
  have f' := f ((mul_le_mul_of_nonneg_left hs.2 x).trans i)
  have g := e α hp t pt ((mul_le_mul_of_nonneg_right (six_le α) pt.le).trans m) s hs
  have h := k (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self t hs.1.le).trans (b.trans w)⟩
  rw [free_zero] at h
  rw [pulseSlope_zero] at g
  let P := pulseSlope d₀.profile.data α s + intercept d₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (free (t-s) P) _).trans ?_
  rw [← map_sub,(free _).norm_map]
  have z : ‖free (t-s) P - affine d₀ (α 0) (α 2)‖ ≤ δ*(α 0+α 2)+δ/2 := by
    rw [show P = _ + _ from rfl,map_add,affine,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add g h)
  exact (add_le_add f' z).trans_eq (by ring)

theorem electric_six (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < δ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ t > (0:ℝ), Angular.six α * t ≤ c →
      ‖normalizedElectric d t - affine d₀ (α 0) (α 2)‖ ≤ δ * (1+α 0+α 2) := by
  let η := δ / (‖project‖ + 1)
  have j : 0 < η := by unfold η; positivity
  obtain ⟨c,q,o⟩ := field_six d₀ j
  refine ⟨c,q,?_⟩
  intro α hp d r t pt ht
  have y := slope_electric d ((slope_iff d₀ r hp).mpr rfl)
  have z := project.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one)
    (normalizedChange d t - affine d₀ (α 0) (α 2))
  rw [map_sub,y] at z
  refine z.trans ((mul_le_mul_of_nonneg_left (o α hp d r t pt ht) (by positivity)).trans_eq ?_)
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : ‖project‖+1 ≠ 0)]

end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
