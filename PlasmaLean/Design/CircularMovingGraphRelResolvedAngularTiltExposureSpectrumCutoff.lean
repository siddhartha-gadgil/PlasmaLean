/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumAbove

/-! # Exact threshold for a common bounded-exposure activation guarantee -/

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


/-- Arbitrarily fast pulses along the two pure active modes suffice.
An all-rate realized device supplies this condition. -/
def BothModes (_d₀ : BalancedPulse b W S w Λ L F hi rate) : Prop :=
  ∀ i : Fin 6, i = 0 ∨ i = 2 → ∀ N ≥ (1:ℝ),
    ∃ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) ∧ N ≤ intensity α ∧ α i = intensity α ∧
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Nonempty (Measurement d)

theorem both_modes (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (x : ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∃ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), Nonempty (Measurement d)) :
    BothModes d₀ := by
  intro i h N n
  let α : Fin 6 → ℝ := fun j => if j = i then N else 0
  have p (j) : 0 ≤ α j := by
    unfold α
    split
    · exact zero_le_one.trans n
    exact le_rfl
  have z : intensity α = N := by
    rcases h with rfl|rfl <;> norm_num [Relaxation.intensity,α]
  exact ⟨α,p,z.ge,by rw [z];simp [α],x α p⟩

/-- Every detector reaches the specified positive normalized level
within one common finite exposure horizon. -/
def Guaranteed (_d₀ : BalancedPulse b W S w Λ L F hi rate) (δ E : ℝ) : Prop :=
  ∃ U > (0:ℝ), ∃ N ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → N ≤ intensity α →
  ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ x : Measurement d,
    Active (electricJoules d) (intensity α) U E ∧
    ∀ D : Set Space, MeasurableSet D → rim v w Λ δ ⊆ D → D ⊆ expand Λ v.W →
    ∀ e : Space, ‖e‖ = 1 → Active (measuredJoules d D e x) (intensity α) U E

theorem Threshold.criterion (cut : Threshold d₀ δ E) (h : Polarized d₀ m C)
    (o : 0 < δ) (p : BothModes d₀) {l : ℝ} (k : 0 < l) :
    Guaranteed d₀ δ l ↔ l < E := by
  constructor
  · rintro ⟨U,u,N,n,y⟩
    obtain ⟨i,v,e,g,_,r⟩ := cut.obstruct h o
    obtain ⟨N',_,z⟩ := r U u
    obtain ⟨α,a,b,j,d,⟨x⟩⟩ := p i v (max N N') (n.trans (le_max_left ..))
    obtain ⟨m,f⟩ := max_le_iff.mp b
    obtain ⟨t,l₀,l₁⟩ := (y α a m d x).2 _ (measurable_rim (d:=d) δ)
      Subset.rfl (rim_inside d δ) e g
    exact l₁.ge.trans_lt (z α a f j d x t l₀)
  intro m
  obtain ⟨U,u,N,n,y⟩ := cut.below h o m
  exact ⟨U,u,N,n,fun α a b d x => y α a b d x l ⟨k,le_rfl⟩⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
