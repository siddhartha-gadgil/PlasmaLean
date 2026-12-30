/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerRelative

/-! # A two-sided duration for fixed relative accuracy -/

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


/-- Accuracy holds throughout a prescribed initial interval. Accuracy even at
a single positive time in the pulse implies the upper bound. No monotonicity
of the measured signal is required. -/
structure TimeBand (Y : ℝ → ℝ) (H η R a b : ℝ) : Prop where
  positive : 0 < H
  inside : a/R ∈ Ioc (0:ℝ) 1
  early : ∀ t ∈ Ioc (0:ℝ) (a/R), |Y t - H*t^4| ≤ η*(H*t^4)
  necessary : ∀ t ∈ Ioc (0:ℝ) 10, |Y t - H*t^4| ≤ η*(H*t^4) → t ≤ b/R

def lateBound (N m η : ℝ) := Real.sqrt (N / ((1-η)*m)) + 1

theorem timeBand_of_bounds {N m η R a H : ℝ} {Y : ℝ → ℝ}
    (q : η < 1) (h : 0 < m) (p : 1 ≤ R) (i : a ∈ Ioc (0:ℝ) 1)
    (j : m*R^2 ≤ H) (l : ∀ t ∈ Icc (0:ℝ) 10, Y t ≤ N*t^2)
    (e : ∀ t ∈ Ioc (0:ℝ) 1, R*t ≤ a → |Y t - H*t^4| ≤ η*(H*t^4)) :
    TimeBand Y H η R a (lateBound N m η) := by
  have r := zero_lt_one.trans_le p
  have u : a/R ≤ 1 := (div_le_one r).mpr (i.2.trans p)
  refine ⟨lt_of_lt_of_le (by positivity) j,⟨div_pos i.1 r,u⟩,?_,?_⟩
  · intro t ht
    exact e t (Ioc_subset_Ioc_right u ht)
      (by rw [mul_comm]; exact (le_div_iff₀ r).mp ht.2)
  intro t ht z
  have w := duration_of_error h q r j (le_refl _) (l t (Ioc_subset_Icc_self ht)) ht.1 z
  exact (w.trans (min_le_right ..)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r.le)

theorem total_of_band {d₀ : BalancedPulse b W S w Λ L F hi rate}
    {m η a : ℝ} (p : ∀ i, 0 ≤ α i) (r : Measurement dc)
    (q : η < 1) (h : 0 < m) (i : a ∈ Ioc (0:ℝ) 1)
    (j : m*(1+α 0+α 2)^2 ≤ coefficient d₀ (α 0) (α 2))
    (e : ∀ t ∈ Ioc (0:ℝ) 1, (1+α 0+α 2)*t ≤ a →
      let H := coefficient d₀ (α 0) (α 2)
      |electricJoules dc t - H*t^4| ≤ η*(H*t^4)) :
    TimeBand (electricJoules dc) (coefficient d₀ (α 0) (α 2)) η (1+α 0+α 2) a
      (lateBound (linearPrice b w Λ L) m η) :=
  timeBand_of_bounds q h ((le_add_of_nonneg_right (p 0)).trans
    (le_add_of_nonneg_right (p 2))) i j (fun _ ht => electric_linear r ht) e

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
