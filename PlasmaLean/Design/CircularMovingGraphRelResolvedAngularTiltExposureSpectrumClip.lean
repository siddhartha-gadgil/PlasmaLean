/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumBranchEnergy

/-! # Finite exposure allocation for every Maxwell limit -/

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


def Saturated (d₀ : BalancedPulse b W S w Λ L F hi rate) (U η : ℝ) : Prop :=
  ∀ i, i = 0 ∨ i = 2 → ∀ t ≥ U,
    ‖Relaxation.average d₀.profile.data i t - Relaxation.share d₀.profile.data i‖ ≤ η

theorem saturated (d₀ : BalancedPulse b W S w Λ L F hi rate) (p : 0 < η) :
    ∃ U ≥ (1:ℝ), Saturated d₀ U η := by
  obtain ⟨U,i⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp
    (average_full d₀.profile.data 0)) η p)
  obtain ⟨V,j⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp
    (average_full d₀.profile.data 2)) η p)
  refine ⟨max 1 (max U V),le_max_left ..,?_⟩
  intro a r t h
  obtain ⟨u,v⟩ := max_le_iff.mp ((le_max_right ..).trans h)
  rw [← dist_eq_norm]
  rcases r with rfl|rfl
  · exact (i _ u).le
  exact (j _ v).le

theorem Saturated.clip {i : Fin 6} (h : Saturated d₀ U η) (u : 0 ≤ U) (p : 0 < η)
    (r : i = 0 ∨ i = 2) (x : A ∈ branch d₀ i) :
    ∃ s ∈ Icc (0:ℝ) U, ‖Relaxation.average d₀.profile.data i s - A‖ ≤ 2*η := by
  rcases x with x|⟨s,o,rfl⟩
  · exact ⟨U,⟨u,le_rfl⟩,x ▸ (h i r U le_rfl).trans (by linarith)⟩
  rcases le_total s U with k|k
  · exact ⟨s,⟨o,k⟩,by rw [sub_self,norm_zero]; positivity⟩
  refine ⟨U,⟨u,le_rfl⟩,?_⟩
  have l := norm_sub_le (Relaxation.average d₀.profile.data i U -
    Relaxation.share d₀.profile.data i)
    (Relaxation.average d₀.profile.data i s - Relaxation.share d₀.profile.data i)
  rw [sub_sub_sub_cancel_right] at l
  exact l.trans ((add_le_add (h i r U le_rfl) (h i r s k)).trans (by linarith))

theorem Saturated.outer (h : Saturated d₀ U η) (i : 0 ≤ s) (j : 0 ≤ t)
    (x : 2*U ≤ s+t) :
    ∃ A ∈ limitSet d₀, ‖Relaxation.profile d₀.profile.data s t - A‖ ≤ η := by
  rcases le_total s t with l|l
  · refine ⟨_,.inl ⟨_,.inr ⟨s,i,rfl⟩,rfl⟩,?_⟩
    rw [Relaxation.profile,add_sub_add_left_eq_sub]
    exact h 2 (.inr rfl) t (by linarith)
  refine ⟨_,.inr ⟨_,.inr ⟨t,j,rfl⟩,rfl⟩,?_⟩
  rw [Relaxation.profile,add_sub_add_right_eq_sub]
  exact h 0 (.inl rfl) s (by linarith)

theorem Saturated.inner (h : Saturated d₀ U η) (u : 0 ≤ U) (p : 0 < η)
    (b : 2*U ≤ R) (x : A ∈ limitSet d₀) :
    ∃ s ≥ (0:ℝ), ∃ t ≥ (0:ℝ), s+t = R ∧
      ‖Relaxation.profile d₀.profile.data s t - A‖ ≤ 3*η := by
  rcases x with ⟨V,y,rfl⟩|⟨V,y,rfl⟩
  · obtain ⟨s,i,k⟩ := h.clip u p (.inl rfl) y
    have w : U ≤ R-s := by linarith only [b,i.2]
    refine ⟨s,i.1,R-s,u.trans w,by ring,?_⟩
    rw [Relaxation.profile,add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add k (h 2 (.inr rfl) _ w)).trans (by linarith))
  obtain ⟨t,i,k⟩ := h.clip u p (.inr rfl) y
  have w : U ≤ R-t := by linarith only [b,i.2]
  refine ⟨R-t,u.trans w,t,i.1,by ring,?_⟩
  rw [Relaxation.profile,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (h 0 (.inl rfl) _ w) k).trans (by linarith))

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
