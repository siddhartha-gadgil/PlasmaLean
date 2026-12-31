/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFinitePath

/-! # Uniform finite exposure approximation for every active split -/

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


def finiteSet (d₀ : BalancedPulse b W S w Λ L F hi rate) (U : ℝ) :=
  path d₀ U '' Icc (0:ℝ) 1

def Series.scaled (s : Series d₀ R) (t : ℝ) (a : Icc (0:ℝ) R) :=
  (min 1 (R*t))⁻¹ • Relaxation.velocity (s.pulse a) t

theorem ratio (h : 0 < R) (a : Icc (0:ℝ) R) : a.val/R ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg a.property.1 h.le,(div_le_iff₀ h).mpr (by simpa using a.property.2)⟩

theorem finite_scale (d₀ : BalancedPulse b W S w Λ L F hi rate) (i : 0 ≤ U)
    (p : 0 < η) :
    ∃ N ≥ (1:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1, ∃ δ > (0:ℝ),
    ∀ t ∈ Ioc (0:ℝ) σ, ∀ R ≥ N, |R*t-U| ≤ δ →
    ∀ s : Series d₀ R, ∀ a, ‖s.scaled t a - path d₀ U (a.val/R)‖ ≤ η := by
  obtain ⟨δ,q,w⟩ := path_uniform d₀ i (half_pos p)
  obtain ⟨N,_,σ,o,h⟩ := relative_profile d₀ (half_pos p)
  refine ⟨max 1 N,le_max_left ..,σ,o,δ,q,?_⟩
  intro t ht R r u s a
  have z := zero_lt_one.trans_le ((le_max_left ..).trans r)
  have y := w _ (mul_pos z ht.1).le u _ (ratio z a)
  have x := h _ (s.positive a) (((le_max_right ..).trans r).trans (s.sum a).ge)
    _ (s.measured a) _ ht
  rw [show s.rates a 0 + s.rates a 2 = R from s.sum a] at x
  have l : ‖s.scaled t a - path d₀ (R*t) (a.val/R)‖ ≤ η/2 := by
    rw [← s.first a,path_split d₀ (s.sum a) z ht.1,Series.scaled,← smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_min zero_le_one (mul_pos z ht.1).le)),
      inv_mul_eq_div,div_le_iff₀ (lt_min zero_lt_one (mul_pos z ht.1))]
    exact x
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add l y).trans (by linarith))

theorem Series.finite_near {s : Series d₀ R} (h : 0 < R)
    (w : ∀ a, ‖s.scaled t a - path d₀ U (a.val/R)‖ ≤ η) :
    Near (Set.range (s.scaled t)) (finiteSet d₀ U) η := by
  constructor
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨_,ratio h a,rfl⟩,by rw [dist_eq_norm]; exact w a⟩
  rintro _ ⟨x,y,rfl⟩
  let a : Icc (0:ℝ) R :=
    ⟨x*R,mul_nonneg y.1 h.le,mul_le_of_le_one_left h.le y.2⟩
  have g := w a
  rw [show a.val/R = x from mul_div_cancel_right₀ _ h.ne'] at g
  exact ⟨_,⟨a,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact g⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
