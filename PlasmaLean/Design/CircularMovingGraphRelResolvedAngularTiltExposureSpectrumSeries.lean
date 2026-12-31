/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumAllocation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Readings from arbitrary selections for all splits of a fixed rate -/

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


/-- Choose one pulse at each split of `R`. The four unobserved rates,
selection of the pulse, and measurement can all depend on the split. -/
structure Series (_d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ) where
  rates : Icc (0:ℝ) R → Fin 6 → ℝ
  positive : ∀ a i, 0 ≤ rates a i
  sum : ∀ a, intensity (rates a) = R
  first : ∀ a, rates a 0 = a
  pulse : ∀ a, BalancedPulse b W S w Λ L F hi (fun i z => rates a i/z^3)
  measured : ∀ a, Measurement (pulse a)

theorem Series.exists (d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (x : ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Nonempty (Measurement d))
    (u : Icc (0:ℝ) R → Fin 6 → ℝ) (v : ∀ a i, 0 ≤ u a i) :
    ∃ s : Series d₀ R, ∀ a i, i ≠ 0 → i ≠ 2 → s.rates a i = u a i := by
  let α (a : Icc (0:ℝ) R) (i : Fin 6) := if i = 0 then a.val else
    if i = 2 then R - a.val else u a i
  have h (a i) : 0 ≤ α a i := by
    unfold α
    split_ifs
    · exact a.property.1
    · exact sub_nonneg.mpr a.property.2
    · exact v a i
  choose d k using fun a => x (α a) (h a)
  have f (a) : intensity (α a) = R := by
    norm_num [α,Relaxation.intensity]
  exact ⟨⟨α,h,f,fun a => by simp [α],d,fun a => Classical.choice (k a)⟩,
    by intro a i p q;change α a i = u a i;simp [α,p,q]⟩

def Series.velocities (s : Series d₀ R) (t : ℝ) : Set MaxwellGroup.State :=
  Set.range fun a => Relaxation.velocity (s.pulse a) t

/-- Both inclusions with actual witnesses. This also controls Hausdorff
distance when the two sets need not be closed. -/
structure Near {E : Type} [MetricSpace E] (X Z : Set E) (η : ℝ) : Prop where
  forward : ∀ A ∈ X, ∃ B ∈ Z, dist A B ≤ η
  backward : ∀ B ∈ Z, ∃ A ∈ X, dist B A ≤ η

theorem Near.hausdorff {E : Type} [MetricSpace E] {X Z : Set E}
    (k : Near X Z η) (p : 0 ≤ η) : hausdorffDist X Z ≤ η :=
  hausdorffDist_le_of_mem_dist p k.forward k.backward

theorem MaxwellRange.near (h : MaxwellRange d₀ R t η) (s : Series d₀ R) :
    Near (s.velocities t) (limitSet d₀) η := by
  constructor
  · rintro _ ⟨a,rfl⟩
    obtain ⟨A,y,w⟩ := h.upper _ (s.positive a) (s.sum a) _ (s.measured a)
    exact ⟨A,y,by rwa [dist_eq_norm]⟩
  intro A y
  obtain ⟨a,u,w⟩ := h.lower _ y
  let i : Icc (0:ℝ) R := ⟨a,u⟩
  exact ⟨_,⟨i,rfl⟩,by rw [dist_comm,dist_eq_norm]; exact w _ (s.positive i) (s.sum i) (s.first i) _ (s.measured i)⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
