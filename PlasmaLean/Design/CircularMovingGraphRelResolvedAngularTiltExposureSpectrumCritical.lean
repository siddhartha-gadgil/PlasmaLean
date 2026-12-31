/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumPlateau

/-! # An active mode witnessing obstruction at the threshold -/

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


variable {i : Fin 6}

theorem sees_of_visible (h : Visible (current₀ d₀) P) :
    ∃ j > (0:ℝ), Sees d₀ P j := by
  have x := norm_pos_iff.mpr (average_bright d₀ h (.inl rfl) zero_lt_one).nonzero
  have y := norm_pos_iff.mpr (average_bright d₀ h (.inr rfl) zero_lt_one).nonzero
  refine ⟨_,lt_min x y,?_⟩
  intro i r
  rcases r with rfl|rfl
  · exact min_le_left ..
  exact min_le_right ..

theorem single_mode (r : i = 0 ∨ i = 2) (a : α i = intensity α) :
    energyRay d₀ α P t = energyRate ‖P (Relaxation.average d₀.profile.data i (intensity α*t))‖ := by
  rw [energyRay,Relaxation.profile,← a]
  unfold Relaxation.intensity at a
  rcases r with rfl|rfl
  · rw [show α 2 = 0 by linarith,zero_mul,Relaxation.average_zero,add_zero]
  rw [show α 0 = 0 by linarith,zero_mul,Relaxation.average_zero,zero_add]

theorem suppress (h : Visible (current₀ d₀) P) (r : i = 0 ∨ i = 2)
    (o : 0 < U) :
    ∃ N ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α → α i = intensity α →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Measurement d →
    ∀ {Y : ℝ → ℝ} {G : ℝ}, Readout d₀ d P Y G →
    ∀ t ∈ Ioc (0:ℝ) (U/intensity α), perSquare Y t < plateau d₀ P i := by
  let V := energyRate ‖P (Relaxation.average d₀.profile.data i U)‖
  have k : 0 < V := energyRate_pos (norm_pos_iff.mpr (average_bright d₀ h r o).nonzero)
  have q := below_plateau h r o.le
  let η := (plateau d₀ P i - V)/(2*V)
  have l : 0 < η := div_pos (sub_pos.mpr q) (by positivity)
  have s : (1+η)*V < plateau d₀ P i := by
    have j : η*(2*V) = plateau d₀ P i - V := div_mul_cancel₀ _ (by positivity)
    change V < plateau d₀ P i at q
    linarith only [j,q]
  obtain ⟨j,m,y⟩ := sees_of_visible h
  obtain ⟨N,_,σ,u,f⟩ := uniform_stable d₀ m l
  refine ⟨max 1 (max N (U/σ)),le_max_left ..,?_⟩
  intro α p n g d x Y G a t ht
  obtain ⟨v,z⟩ := max_le_iff.mp n
  obtain ⟨z₁,z₂⟩ := max_le_iff.mp z
  have b := zero_lt_one.trans_le v
  have t₀ : U/intensity α ≤ σ := (div_le_iff₀ b).mpr ((div_le_iff₀' u.1).mp z₂)
  have o := (abs_le.mp (f α p z₁ d x a h y t ⟨ht.1,ht.2.trans t₀⟩)).2
  have w : energyRay d₀ α P t ≤ V := by
    rw [single_mode r g]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mode_mono h r (mul_pos b ht.1).le ((le_div_iff₀' b).mp ht.2)) 2) unit_pos.le
  exact lt_of_le_of_lt (by linarith only [o] :
    perSquare Y t ≤ (1+η)*energyRay d₀ α P t)
    ((mul_le_mul_of_nonneg_left w (by positivity)).trans_lt s)

theorem weaker (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (P : MaxwellGroup.State →L[ℝ] H) :
    ∃ i : Fin 6, (i = 0 ∨ i = 2) ∧ plateau d₀ P i = critical d₀ P := by
  rcases le_total (plateau d₀ P 0) (plateau d₀ P 2) with x|x
  · exact ⟨0,.inl rfl,(min_eq_left x).symm⟩
  exact ⟨2,.inr rfl,(min_eq_right x).symm⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
