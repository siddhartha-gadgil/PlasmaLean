/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetAvailable

/-! # Transferring the comparison estimate through the sampled subsequence -/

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
open Rel.Kernel.Local.Reaction
open Average (Spacetime)
open Angular

variable {A₁ : ℝ} {u₁ u₂ u₃ : Species.Phase → ℝ} {u₄ : ℕ → Species.Phase → ℝ}
variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
  {r : Measurement dc} {f : ℝ → Species.Phase → ℝ} {H : Species.Phase → ℝ}

/-- The tolerance and the pulse determine a time interval. The
approximation index inside this interval can depend on time. -/
def ComparisonAtLaunch (dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3))
    (H : Species.Phase → ℝ) : Prop :=
  ∀ η > (0:ℝ), ∃ τ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) τ, ∀ᶠ n in atTop,
    Angular.Bound (t⁻¹ • (⇑((dc.evolution.run n).f t) -
      angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t) - H) η

def realized (r : Measurement dc) (H : Species.Phase → ℝ) (t : ℝ) :=
  if u : ∃ g, available r t g then u.choose
  else angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun i z => α i/z^3) t + t • H

theorem realized_rep (r : Measurement dc) (H : Species.Phase → ℝ) :
    Represents r (realized r H) := by
  filter_upwards [weak_representatives r] with t a
  rw [realized,dite_eq_left a]
  exact ⟨a.choose_spec.1,a.choose_spec.2.1⟩

theorem phase_transfer (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (b : MemLp H 2 Species.ν) (a : ComparisonAtLaunch dc H) :
    PhaseExpansion x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α (realized r H) H := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η h
  by_cases top : η = ⊤
  · exact Eventually.of_forall fun _ => top ▸ le_top
  obtain ⟨δ,j,k⟩ := a η.toReal (ENNReal.toReal_pos h.ne' top)
  filter_upwards [Ioc_mem_nhdsGT j.1] with t ht
  have s : t ∈ Ioc (0:ℝ) 10 := ⟨ht.1,ht.2.trans (j.2.trans (by norm_num))⟩
  unfold quotient defect realized
  split
  next i =>
    have w := lower_quotient i.choose_spec.1
      (angular_memLp dc.profile.data (cubic_measurable α) (cubic_nonneg p) 2 s.1.le) b
      (Eventually.of_forall fun n => (all_runs dc s (dc.evolution.z n)).1) i.choose_spec.2.2
      ENNReal.toReal_nonneg (dc.evolution.sample.mono.tendsto_atTop.eventually (k t ht))
    exact w.eLp.trans_eq (ENNReal.ofReal_toReal top)
  rw [add_sub_cancel_left,inv_smul_smul₀ s.1.ne',sub_self,eLpNorm_zero]
  exact h.le

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
