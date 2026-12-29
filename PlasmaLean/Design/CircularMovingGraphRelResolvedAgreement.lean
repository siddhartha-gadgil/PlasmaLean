/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedLocal

/-! # Homogeneous local agreement at every time, including both endpoints -/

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

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {P' : ℝ}
    {b : Space} {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell} {A : ℝ}
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior
open Average (Spacetime)

namespace Solution
variable {pt : (0:ℝ) ≤ 10}
    (d : Solution v pw pl e 10 pt P P₀ R N Q L s rate f₀ 10)

/-- Exhaust the open interval by a countable family of strict prefixes
and then use weak continuity, including the prescribed final time. -/
theorem agreement (g : d.Traced u)
    (pm : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate)
    (r : ReferenceCell v.a s P 10 L Y V') (cv : Continuous V') (m : 0 ≤ M)
    (bd : ∀ t ∈ Icc 0 10, ∀ z, value Y t z ∈ Icc 0 M)
    (hit : ∀ᵐ z ∂ν, z.1 ∈ ball b 12 → f₀ z = value Y 0 z.2)
    (quiet : WaveZone.Stationary (field v pw pl) b 13) :
    ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ w ∂volume.restrict (ball b 1), u t w = V' t := by
  have init : phaseDistance 0 b 12 f₀ Y 0 = 0 := by
    rw [phaseDistance_eq,zero_add]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hit,ae_restrict_mem
      (measurableSet_ball.prod MeasurableSet.univ)] with z hz h
    simp [hz h.1]
  have ch : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  apply Every.local_eq g d.whole pm ch.measurable
    ((ch.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) d.meas sg b cv

  let t (n : ℕ) : ℝ := 10-1/(n+1:ℝ)
  have tt : Tendsto t atTop (𝓝 10) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (10:ℝ)
  have j (n : ℕ) : ∀ᵐ s ∂volume, s ∈ Ioo 0 (t n) →
      ∀ᵐ x ∂volume.restrict (ball b 1), u s x = V' s := by
    have h : 1/(n+1:ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact le_add_of_nonneg_left (by positivity)
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (d.patch_on g (show 0 ≤ t n by unfold t; linarith)
        (sub_lt_self _ (by positivity)) r m bd init quiet)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (ae_all_iff.mpr j)]
    with s hs h
  obtain ⟨n,y⟩ := (tt.eventually (lt_mem_nhds hs.2)).exists
  exact h n ⟨hs.1,y⟩

end Solution

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
