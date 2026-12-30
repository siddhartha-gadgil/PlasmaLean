/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceTiming

/-! # One set of electric constants independent of polarization -/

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


namespace Sensor
open Real Forms Contract

variable {R c₁ c₂ : ℝ} {m n : ℝ → ℝ}

/-- The lower calibration depends on the chosen rim. The upper calibration
is the same as for total electric energy. Both are independent of the
direction, all six rates, and the choice of a larger detector. -/
structure Polarized (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (n : ℝ → ℝ) (c₂ : ℝ) : Prop where
  positive : ∀ δ > (0:ℝ), 0 < n δ
  ceiling : 0 < c₂
  growth : ∀ δ > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → ∀ s t : ℝ, factor d₀ δ e s t = 1+s+t
  bounds : ∀ δ > (0:ℝ), ∀ D : Set Space, rim v w Λ δ ⊆ D →
    ∀ e : Space, ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ),
      let k := 1+s+t
      let H := price D e (affine d₀ s t)
      let Y := coefficient d₀ s t
      n δ*k^2 ≤ H ∧ H ≤ Y ∧ Y ≤ c₂*k^2
  timing : Synchronized d₀

theorem Polarized.table (a : Polarized d n c₂) :
    DirectionTable d (fun δ _ => n δ) (fun _ _ => c₂) := by
  refine ⟨?_⟩
  intro δ h e l
  refine ⟨a.positive δ h,a.ceiling,?_⟩
  intro s hs t ht
  rw [a.growth δ h e l]
  obtain ⟨i,j,k⟩ := a.bounds δ h _ Subset.rfl e l s hs t ht
  exact ⟨i,j.trans k⟩

theorem SharpSpan.calibrate (a : SharpSpan v) (o : Rolling (outsideRegion v) R)
    (thin : w/Λ < R) (r₀ : Measurement dc) (p₀ : ∀ i, 0 ≤ α i)
    (pos : ∀ δ > (0:ℝ), 0 < m δ) (q : 0 < c₂)
    (run : ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => ξ i/z^3),
      ∃ r : Measurement d, CommonResponse dc m c₁ c₂ r) :
    ∃ n : ℝ → ℝ, (∀ δ > (0:ℝ), n δ ≤ m δ) ∧ Polarized dc n c₂ := by
  choose! μ j k using fun (δ : ℝ) (h : 0 < δ) => a.envelope o thin r₀ p₀ h
  refine ⟨fun δ => min (m δ) (μ δ),fun _ _ => min_le_left ..,
    fun δ h => lt_min (pos δ h) (j δ h),q,?_,?_,a.timing o thin r₀ p₀⟩
  · intro δ h e l s t
    exact ite_eq_right (a.active (d:=dc) o thin h l)
  intro δ h D sub e l s hs t ht _ _ _
  let ξ := fun i : Fin 6 => if i = 0 then s else t
  have p : ∀ i, 0 ≤ ξ i := by
    intro i
    unfold ξ
    split <;> assumption
  obtain ⟨d,r,y⟩ := run ξ p
  have u := price_upper dc p r D l
  have z := y.range.2
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans
    (k δ h D sub e l s hs t ht),?_,?_⟩
  · simpa [ξ] using u
  · simpa [ξ] using z

theorem lower_response {r : Measurement dc} (x : CommonResponse d m c₁ c₂ r)
    (k : ∀ δ > (0:ℝ), n δ ≤ m δ) : CommonResponse d n c₁ c₂ r := by
  refine ⟨x.current,x.range,x.quartic,?_,x.meters,?_⟩
  · exact fun δ h e l => (k δ h).trans (x.prices δ h e l)
  intro δ h
  filter_upwards [x.early δ h] with t p e l
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (k δ h) (by norm_num)) (by positivity)) (p e l)

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
