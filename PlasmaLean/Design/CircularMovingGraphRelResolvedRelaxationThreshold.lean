/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCurve

/-! # A unique positive exposure for each prescribed loss -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}

def Threshold (P : MaxwellGroup.State →L[ℝ] H) (x y η z : ℝ) : Prop :=
  0 < z ∧ curve l P x y z = (1-η) * peak l P x y

theorem threshold_unique (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) (a : 0 < η) (b : η < 1) :
    ∃! z, Threshold d.profile.data P x₁ x₂ η z := by
  let f := curve d.profile.data P x₁ x₂
  let y := (1-η) * peak d.profile.data P x₁ x₂
  have u := peak_pos d h p q k
  have e : 0 < y := mul_pos (sub_pos.mpr b) u
  have j : y < peak d.profile.data P x₁ x₂ :=
    mul_lt_of_lt_one_left u (sub_lt_self _ a)
  obtain ⟨s,(s₀ : 0 < s),hs⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and ((curve_zero d.profile.data P p q).eventually
      (lt_mem_nhds j))).exists
  obtain ⟨t,m,ht⟩ := ((eventually_gt_atTop s).and
    ((curve_top d.profile.data P p q).eventually (gt_mem_nhds e))).exists
  have c : ContinuousOn f (Icc s t) :=
    (curve_cont _ _ p q).mono (fun _ r => lt_of_lt_of_le s₀ r.1)
  obtain ⟨z,r,g⟩ := intermediate_value_Ioo' m.le c (show y ∈ Ioo (f t) (f s) from ⟨ht,hs⟩)
  have l := s₀.trans r.1
  exact ⟨z,⟨l,g⟩,fun _ w => (curve_strict d h p q k).injOn w.1 l (w.2.trans g.symm)⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
