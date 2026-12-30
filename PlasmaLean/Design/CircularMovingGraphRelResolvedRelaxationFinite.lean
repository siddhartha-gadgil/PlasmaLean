/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationEnergy

/-! # Finite exposure limits and the small-argument slope of the profile -/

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

variable {ι : Type} {u₀ : Filter ι} {t₀ : ι → ℝ} {ξ : ι → Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi rate}
    {d' : ∀ n, BalancedPulse b W S w Λ L F hi (fun i z => ξ n i / z^3)}


theorem finite_field (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (p : ∀ n i, 0 ≤ ξ n i) (r : ∀ n, Measurement (d' n))
    (h : Tendsto t₀ u₀ (𝓝[>] 0)) (x : 0 ≤ s) (y : 0 ≤ t)
    (a : Tendsto (fun n => ξ n 0*t₀ n) u₀ (𝓝 s))
    (g : Tendsto (fun n => ξ n 2*t₀ n) u₀ (𝓝 t)) :
    Tendsto (fun n => velocity (d' n) (t₀ n)) u₀ (𝓝 (profile d₀.profile.data s t)) := by
  apply profile_limit (d₀:=d₀) p r h
  have m (i : Fin 6) : ∀ᶠ n in u₀, ξ n i * t₀ n ∈ Ici (0:ℝ) :=
    (h.eventually self_mem_nhdsWithin).mono fun n v => mul_nonneg (p n i) (le_of_lt v)
  exact ((average_cont d₀.profile.data 0 s x).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨a,m 0⟩)).add
      ((average_cont d₀.profile.data 2 t y).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨g,m 2⟩))

include l

theorem small_slope (i : Fin 6) :
    Tendsto (fun s : ℝ => s⁻¹ • average l i s) (𝓝[>] 0)
      (𝓝 ((2:ℝ)⁻¹ • (-scatter l i))) := by
  have h : Tendsto (fun s : ℝ => s⁻¹ • response l i s) (𝓝[>] 0) (𝓝 (-scatter l i)) := by
    refine (transient_limit l i).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [response_eq l i (le_of_lt hs),neg_smul,smul_neg,inv_smul_smul₀ (ne_of_gt hs)]
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨a,j,e⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h (ball_mem_nhds _ p))
  filter_upwards [Ioc_mem_nhdsGT j] with s hs
  have v : IntervalIntegrable (response l i) volume 0 s := by
    simpa only [one_mul] using interval l i zero_le_one hs.1.le
  have w := ramp_estimate (A:=-scatter l i) (K:=ε) hs.1 v
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ m => by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (e (Ioc_subset_Ioc_right hs.2 m))).le)
  have a₀ := average_scaled l i 1 hs.1
  simp only [one_mul] at a₀
  rw [dist_eq_norm,a₀,smul_smul,← mul_inv,← sq]
  exact w.trans_lt (half_lt_self p)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
