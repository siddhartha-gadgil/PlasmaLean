/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitGain

/-! # Large active rates and optimized quartic forecasts -/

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

/-- The data determine both a release-coefficient clock and a second,
strictly longer clock for fitting any one coefficient to the whole prefix.
The second clock also controls two-point fits at release and a later time. -/
structure Law (P : MaxwellGroup.State →L[ℝ] H)
    (α : Fin 6 → ℝ) (Y : ℝ → ℝ) (M η k : ℝ) : Prop where
  exact : Timed l P α Y M η k
  prefixes : Uniform Y (curve l P (shares α 0) (shares α 2)) (intensity α)
    (peak l P (shares α 0) (shares α 2)) k
  unique : ∃! z, Threshold l P (shares α 0) (shares α 2) (expanded η) z
  times : ∀ z, Threshold l P (shares α 0) (shares α 2) (expanded η) z →
    Timing Y M η (intensity α) z k
  gain : ∀ x z, Threshold l P (shares α 0) (shares α 2) η x →
    Threshold l P (shares α 0) (shares α 2) (expanded η) z → 2*x < (1+η)*z

theorem Law.improvement (a : 0 < η) (e : Law l P α Y₀ H₀ η k) :
    2 * (intensity α * lastHorizon Y₀ H₀ η - k) <
      (1+η) * (intensity α * horizon Y₀ η + k) := by
  obtain ⟨x,i,_⟩ := e.exact.unique
  obtain ⟨z,j,_⟩ := e.unique
  have u := (e.exact.times x i).horizons.2.2
  have v := (e.times z j).horizons.1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [u] :
    intensity α * lastHorizon Y₀ H₀ η - k ≤ x) (by norm_num))
    ((e.gain x z i j).trans_le (mul_le_mul_of_nonneg_left (by linarith only [v]) (by positivity)))

theorem nonnegative (f : Readout d dc P Y₀ H₀) (i : t ∈ Ioc (0:ℝ) 10) :
    0 ≤ Y₀ t := by
  have z := pow_pos i.1 2
  have h : 0 ≤ Y₀ t / t^2 := by
    rw [f.energy _ i]
    exact mul_nonneg unit_pos.le (sq_nonneg _)
  simpa only [zero_mul] using (le_div_iff₀ z).mp h

theorem from_estimate (a : 0 < η) (a' : η < 1) (i : 0 < U) (o : 0 < k)
    (h : Visible (current₀ d) P) (p : ∀ i, 0 ≤ α i)
    (m : Readout d dc P Y₀ H₀)
    (l : U ≤ peak d.profile.data P (shares α 0) (shares α 2))
    (n : cap d (U/2) (expanded η) ≤ intensity α)
    (pr : 0 < ρ) (pu : ρ < U) (pk : ρ ≤ k)
    (pd : 2*ρ ≤ k*U) (ps : 3*ρ ≤ separation d U (expanded η) k)
    (e : Estimate d α P Y₀ H₀ ρ)
    (f : Tendsto (fun t => Y₀ t / t^4) (𝓝[>] 0) (𝓝 H₀))
    (x₀ : Timed d.profile.data P α Y₀ H₀ η k) :
    Law d.profile.data P α Y₀ H₀ η k := by
  have q := shares_pos p 0
  have s := shares_pos p 2
  have t := expand_mem a a'
  have y := (cap_pos d (half_pos i) t.2).trans_le n
  have b : 0 < shares α 0 + shares α 2 := by rw [shares_sum y]; exact zero_lt_one
  have z := curve_zero d.profile.data P q s
  have u := curve_strict d h q s b
  have r {u : ℝ} (hu : 0 < u) := curve_below d h q s b hu
  refine ⟨x₀,?_,threshold_unique d h q s b (a.trans t.1) t.2,?_,?_⟩
  · apply uniform_of_ends o (i.trans_le l) pk (pd.trans (mul_le_mul_of_nonneg_left l o.le))
    · exact fun _ => mul_nonneg unit_pos.le (sq_nonneg _)
    intro T j
    exact endpoints y (pu.trans_le l) j.1 z u.antitoneOn (fun _ v => (r v).le)
      (fun _ w => nonnegative d m ⟨w.1,w.2.trans j.2⟩)
      (fun _ w => e.pulse _ ⟨w.1,w.2.trans j.2⟩)
  · intro x w
    have c := threshold_bound d m.bound q s (half_pos i) t.2 ((half_lt_self i).le.trans l) w
    obtain ⟨v,j⟩ := margins d h m.bound q s b t.2 i o l w
    refine timing_of_bounds f y w.1 o (c.trans n) ?_ ?_
    · let g := peak d.profile.data P (shares α 0) (shares α 2)
      have pg : 0 < g := i.trans_le l
      refine ⟨prescription g ρ (intensity α) η,by unfold prescription; positivity,?_⟩
      intro t ht ht'
      have a₀ := v _ (mul_pos y ht.1) ht'
      rw [w.2] at a₀
      exact before a a' y ht.1 pr ps (e.pulse t ht) a₀ (r (mul_pos y ht.1)).le
    intro t ht H m z
    by_contra! l
    have k := j _ l
    rw [w.2] at k
    exact after a a' y ht.1 pr ps (e.pulse t ht) k e.launch m z
  intro x z₀ j g
  exact relative_gain (curve_convex d h q s b) u z j.1 g.1 a a' (i.trans_le l) j.2 g.2

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
