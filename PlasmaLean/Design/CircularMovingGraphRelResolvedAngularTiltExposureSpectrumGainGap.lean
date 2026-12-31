/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGainFloor

/-! # Growth of the measured profile along each exposure ray -/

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

theorem Rise.component (y : Rise d₀ P a U j) (m : Visible (current₀ d₀) P)
    (r : i = 0 ∨ i = 2) (k : 1 < a) (p : t ∈ Icc (0:ℝ) U) :
    let V := Relaxation.average d₀.profile.data i (t*a) - Relaxation.average d₀.profile.data i t
    Along (current₀ d₀) V ∧ j*t ≤ ‖P V‖ := by
  intro V
  rcases p.1.eq_or_lt with q|q
  · unfold V
    rw [← q,zero_mul,sub_self,mul_zero]
    exact ⟨along_zero _,norm_nonneg _⟩
  refine ⟨(average_increase d₀ m r p.1 (lt_mul_of_one_lt_right q k)).1,?_⟩
  have b := y i r _ p
  rw [gainAt,ite_eq_right q.ne',map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr p.1),inv_mul_eq_div] at b
  exact (le_div_iff₀ q).mp b

theorem Rise.gap (y : Rise d₀ P a U j) (m : Visible (current₀ d₀) P)
    (k : 1 < a) (p : 0 ≤ s) (q : 0 ≤ t) (l : s+t ≤ U) :
    let V := Relaxation.profile d₀.profile.data (s*a) (t*a) -
      Relaxation.profile d₀.profile.data s t
    Along (current₀ d₀) V ∧ j/2*(s+t) ≤ ‖P V‖ := by
  intro V
  obtain ⟨l₁,i⟩ := y.component m (.inl rfl) k ⟨p,(le_add_of_nonneg_right q).trans l⟩
  obtain ⟨l₂,h⟩ := y.component m (.inr rfl) k ⟨q,(le_add_of_nonneg_left p).trans l⟩
  unfold V Relaxation.profile
  rw [add_sub_add_comm]
  refine ⟨l₁.add l₂,?_⟩
  have b := i.trans (m.norm_le l₁ (by rw [add_sub_cancel_left]; exact l₂))
  have c := h.trans (m.norm_le l₂ (by rw [add_sub_cancel_right]; exact l₁))
  linarith only [b,c]

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
