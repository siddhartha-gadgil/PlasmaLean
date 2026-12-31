/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumClock

/-! # The first and last crossings of a positive detection level -/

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

/-- All visits to the given level in the observed interval lie between two
attained times. No monotonicity between them is assumed. -/
structure Crossing (Y : ℝ → ℝ) (E σ l u : ℝ) : Prop where
  left : 0 < l
  right : u ≤ σ
  visits : ∃ s t, l ≤ s ∧ s ≤ t ∧ t ≤ u ∧ Y s = E ∧ Y t = E ∧
    (∀ x ∈ Ioo (0:ℝ) s, Y x < E) ∧ ∀ x ∈ Ioc t σ, E < Y x

variable {l u : ℝ}

theorem Crossing.locates (h : Crossing Y E σ l u) (i : t ∈ Ioc (0:ℝ) σ) :
    (E ≤ Y t → l ≤ t) ∧ (Y t ≤ E → t ≤ u) := by
  obtain ⟨s,b,m,_,j,_,_,p,q⟩ := h.visits
  constructor
  · exact fun e => m.trans <| le_of_not_gt fun k => e.not_gt (p t ⟨i.1,k⟩)
  exact fun e => le_trans (le_of_not_gt fun k => e.not_gt (q t ⟨k,i.2⟩)) j

theorem crossing (y : ContinuousOn Y (Ioc 0 σ)) (p : 0 < l) (v : 0 < u) (q : u ≤ σ)
    (b : ∀ x ∈ Ioo (0:ℝ) l, Y x < E)
    (w : E ≤ Y u) (f : ∀ x ∈ Ioc u σ, E < Y x) :
    Crossing Y E σ l u := by
  have m : l ≤ u := le_of_not_gt fun k => w.not_gt (b u ⟨v,k⟩)
  let k := l/2
  have j : 0 < k := half_pos p
  have i : k < l := half_lt_self p
  have c := i.le.trans m
  let g := fun t => Y (max k (min t u))
  have z : Continuous g := y.comp_continuous
    (continuous_const.max (continuous_id'.min continuous_const)) fun x =>
      ⟨j.trans_le (le_max_left ..),(max_le c (min_le_right ..)).trans q⟩
  have e (x : ℝ) (r : x ∈ Icc k u) : g x = Y x := by
    simp [g,min_eq_left r.2,max_eq_right r.1]
  let K := Icc k u ∩ g ⁻¹' {E}
  have hit {s t : ℝ} (a : k ≤ s) (b : s ≤ t) (d : t ≤ u)
      (x : Y s ≤ E) (j₁ : E ≤ Y t) :
      ∃ v ∈ K, v ∈ Icc s t := by
    obtain ⟨v,h,l⟩ := intermediate_value_Icc b
      (y.mono (Icc_subset_Ioc (j.trans_le a) (d.trans q))) ⟨x,j₁⟩
    have p : v ∈ Icc k u := Icc_subset_Icc a d h
    exact ⟨v,⟨p,(e _ p).trans l⟩,h⟩
  have z₀ := b k ⟨j,i⟩
  obtain ⟨v,v₀,_⟩ := hit le_rfl c le_rfl z₀.le w
  have C : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage z)
  obtain ⟨s,s₀,s₁⟩ := C.exists_isLeast ⟨v,v₀⟩
  obtain ⟨t,t₀,t₁⟩ := C.exists_isGreatest ⟨v,v₀⟩
  have a : Y s = E := (e _ s₀.1).symm.trans s₀.2
  have b' : Y t = E := (e _ t₀.1).symm.trans t₀.2
  have d : l ≤ s := le_of_not_gt fun k => a.not_lt (b s ⟨j.trans_le s₀.1.1,k⟩)
  refine ⟨p,q,s,t,d,s₁ t₀,t₀.1.2,a,b',?_,?_⟩
  · intro x h
    rcases lt_or_ge x k with r|r
    · exact b x ⟨h.1,r.trans i⟩
    apply lt_of_not_ge
    intro n
    obtain ⟨v,v₀,v₁⟩ := hit le_rfl r (h.2.le.trans s₀.1.2) z₀.le n
    exact h.2.not_ge ((s₁ v₀).trans v₁.2)
  intro x h
  rcases lt_or_ge u x with r|r
  · exact f x ⟨r,h.2⟩
  apply lt_of_not_ge
  intro n
  obtain ⟨v,v₀,v₁⟩ := hit (t₀.1.1.trans h.1.le) r le_rfl n w
  exact h.1.not_ge (v₁.1.trans (t₁ v₀))

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
