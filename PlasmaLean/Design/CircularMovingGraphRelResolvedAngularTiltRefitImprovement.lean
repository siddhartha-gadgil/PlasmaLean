/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitLong

/-! # A strict comparison at finite rate, simultaneously for all live meters -/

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

namespace Refit

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {Y₀ : ℝ → ℝ} {H₀ η U k z₀ ρ C : ℝ}
open Sensor

open Exposure
variable {γ m : ℝ}

/-- Below any fixed factor strictly smaller than 2/(1+η), the physical
longest refitted prefix outlasts that multiple of the last true-coefficient
reading. All other angular rates remain completely unrestricted. -/
theorem improvement (i : 0 < C) (a : 0 < η) (a' : η < 1) (g : 0 < γ)
    (u : γ < 2/(1+η)) (o : 0 < δ) (r : δ < η) :
    ∃ N > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ y : Measurement dc,
      (C * (intensity α)^2 ≤ coefficient d (α 0) (α 2) →
        Longer (electricJoules dc) (coefficient d (α 0) (α 2)) η γ δ) ∧
      ∀ D : Set Space, MeasurableSet D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 →
      let H := Sensor.price D e (affine d (α 0) (α 2))
      C * (intensity α)^2 ≤ H →
        Longer (measuredJoules dc D e y) H η γ δ := by
  let m := C/4
  have j : 0 < m := by unfold m; positivity
  obtain ⟨R,_,A,c,h⟩ := all d j a a'
  let B := Price b w Λ L m η
  have l : 0 < 2-γ*(1+η) := sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < 1+η)).mp u)
  let k := (2-γ*(1+η))*A/(2*γ*((1+η)+2))
  have pa := c.1
  have pk : 0 < k := by unfold k; positivity
  have fk : 2*γ*((1+η)+2)*k ≤ (2-γ*(1+η))*A :=
    (mul_div_cancel₀ _ (by positivity : 2*γ*((1+η)+2) ≠ 0)).le
  obtain ⟨N,_,z⟩ := coefficients d i a a' pk
  let ρ := δ*C/2
  have pr : 0 < ρ := by unfold ρ; positivity
  have fρ : ρ ≤ C/2 := by unfold ρ; linarith only [mul_le_of_le_one_left i.le (r.trans a').le]
  have mρ : 2*ρ ≤ δ*C := by unfold ρ; linarith
  obtain ⟨Q,_,z'⟩ := uniform_energy d pr
  refine ⟨max 1 (max R (max B (max N Q))),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro α hp hv dc y
  simp only [max_le_iff] at hv
  obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := hv
  have j₀ := zero_lt_one.trans_le j₁
  have w : early R α = 1+intensity α := by
    rw [early,ite_eq_left (by unfold intensity at j₂; linarith)]
    unfold intensity
    ring
  have price {H : ℝ} (q : C*(intensity α)^2 ≤ H) :
      m*(1+α 0+α 2)^2 ≤ H := by
    rw [add_assoc]
    apply le_trans _ q
    have t := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+intensity α)
        (by linarith only [j₁] : 1+intensity α ≤ 2*intensity α) 2) j.le
    unfold m at t
    change C/4*(1+intensity α)^2 ≤ _
    linarith only [t]
  obtain ⟨v₁,v₂⟩ := h _ hp dc y
  obtain ⟨n₁,n₂⟩ := z _ hp j₄ dc y
  constructor
  · intro t
    have e := z' _ hp j₅ _ y (total_readout d y hp)
    have v := v₁ (price t)
    rw [w,add_assoc] at v
    exact longer d.profile.data (n₁ t) (excursion d hp j₀ (launch_visible d) e o t mρ)
      v a a' j₁ j₃ u g r fk
  intro D m sub e q H t
  have e₀ := z' _ hp j₅ _ y (window_readout d y m sub q)
  have s := e₀.peak_floor d j₀ fρ t
  have x := visible_peak d (shares_pos hp 0) (shares_pos hp 2) ((half_pos i).trans_le s)
  have v := v₂ D m sub e q (price t)
  rw [w,add_assoc] at v
  exact longer d.profile.data (n₂ D m sub e q t) (excursion d hp j₀ x e₀ o t mρ)
    v a a' j₁ j₃ u g r fk

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
