/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestGuaranteed

/-! # Sharp validity time uniformly over sublinear product-rate envelopes -/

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

namespace Mixed

open Sensor
variable {R : ℝ} {Q : ℝ → ℝ}

theorem six_bound (b₀ : Tendsto (fun y => Q y/y) atTop (𝓝 0)) :
    ∀ᶠ y in atTop, 1 ≤ y ∧ ∀ α, Band R Q y α → Angular.six α ≤ 3*α 1 := by
  filter_upwards [b₀.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with y h j
  have p := zero_lt_one.trans_le j
  have o := ((div_lt_one p).mp h).le
  refine ⟨j,?_⟩
  intro α n
  have u (i) : α i ≤ y := by
    by_cases a : i = 1
    · rw [a,n.tritium]
    exact (n.bound i a).trans o
  rw [n.tritium]
  apply max_le
  · linarith only [u 0,u 2,j]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_of_nonneg (n.pos i)]
  linarith only [u i,j]

theorem sharp {m : ℝ → ℝ} {C : ℝ} (h : Polarized d m C) (q : 0 < δ)
    (R : ℝ) (b₀ : Tendsto (fun y => Q y/y) atTop (𝓝 0)) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop, 0 < y ∧ 5*t/y ≤ 1 ∧
      ∀ α, Band R Q y α → ∀ d' : BalancedPulse b W S w Λ L F hi (clock α),
      ∀ r : Measurement d', Tritium.CommonFit d r δ η (c/y) ∧ Obstruction d' r δ t y η := by
  filter_upwards [five_times d q R b₀] with t j
  obtain ⟨u,e,a,g⟩ := j
  refine ⟨u,?_⟩
  filter_upwards [Ioo_mem_nhdsGT a.1] with η m
  have x : η ∈ Ioo (0:ℝ) 1 := ⟨m.1,m.2.trans a.2⟩
  obtain ⟨c,k,l⟩ := guaranteed h q x 3
  refine ⟨x,c,k,?_⟩
  filter_upwards [g,six_bound (R:=R) b₀] with y s n
  refine ⟨s.1,s.2.1,?_⟩
  intro α v d' r
  have w := l α v.pos (n.1.trans_eq v.tritium.symm) (n.2 α v) d' r
  rw [v.tritium] at w
  exact ⟨w,(s.2.2 α v d' r).smaller m.1 m.2.le⟩

end Mixed

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
