/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumThreshold

/-! # Uniform activation below the common threshold -/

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


def Active (Y : ℝ → ℝ) (R U E : ℝ) : Prop :=
  ∃ t ∈ Ioc (0:ℝ) (U/R), perSquare Y t = E

theorem Crossing.active (h : Crossing (perSquare Y) E σ r (a*t))
    (o : 0 < a) (f : t ≤ U/R) :
    Active Y R (a*U) E := by
  obtain ⟨s,b,i,l,u,h₀,_⟩ := h.visits
  have k : s ≤ a*(U/R) := (l.trans u).trans (mul_le_mul_of_nonneg_left f o.le)
  rw [← mul_div_assoc] at k
  exact ⟨s,⟨h.left.trans_le i,k⟩,h₀⟩

theorem Inverse.active {E₀ E₁ : ℝ}
    (y : Inverse d₀ α P Y a U E₀ E₁ σ)
    (h : Visible (current₀ d₀) P) (p : ∀ i, 0 ≤ α i) (v : 0 < intensity α)
    (o : 0 < a) (l : 0 < U)
    (e : E ∈ Ioc (0:ℝ) (energyRay d₀ (shares α) P U)) :
    Active Y (intensity α) (a*U) E := by
  obtain ⟨t,k,g,_,r⟩ := y.normalized E e
  rw [exposure_scaling] at e
  have x : t ≤ U/intensity α := by
    refine le_of_not_gt fun w => ?_
    exact (g.le.trans e.2).not_gt (ray_strict h p v (div_pos l v).le k.le w)
  exact r.active o x

variable {E₁ : ℝ}

theorem Threshold.below (cut : Threshold d₀ δ E₁) (h : Polarized d₀ m C) (o : 0 < δ)
    (e : E < E₁) :
    ∃ U > (0:ℝ), ∃ N ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ x : Measurement d,
    ∀ l ∈ Ioc (0:ℝ) E, Active (electricJoules d) (intensity α) U l ∧
      ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
      ∀ e : Space, ‖e‖ = 1 → Active (measuredJoules d D e x) (intensity α) U l := by
  obtain ⟨U,u,f⟩ := plateau_uniform d₀ (sub_pos.mpr e)
  obtain ⟨_,_,a⟩ := sharp h δ o
  obtain ⟨N,n,_,_,_,_,w⟩ := a 2 (by norm_num) U u
  have y := zero_lt_one.trans_le u
  refine ⟨2*U,by positivity,N,n,?_⟩
  intro α p z d r l j
  have v := (zero_lt_one.trans_le n).trans_le z
  obtain ⟨y₁,y₂⟩ := w α p z d r
  have k := launch_visible d₀
  refine ⟨y₁.active k p v (by norm_num) y ⟨j.1,
    (show l ≤ critical d₀ project - (E₁-E) by linarith only [cut.total,j.2]).trans
      (f α p v electric_projection k)⟩,?_⟩
  intro D m q r e₀ t
  have i := all_visible h o q t
  exact (y₂ D m q r e₀ t).active i p v (by norm_num) y ⟨j.1,
    (show l ≤ critical d₀ (Sensor.probe D e₀) - (E₁-E) by
      linarith only [cut.windows D q e₀ t,j.2]).trans (f α p v (probe_cap _ t) i)⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
