/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRelease

/-! # A strict event-yield threshold in a uniform relative ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open PhaseData

/-- The denominator includes an allowance for the full relative error
in the nominal electron count. This is a fusion-to-preparation ratio
with a specified budget per electron, before engineering costs. -/
def preparation (v : TraceVacuum l j A₀ B₀ D₀ E₀) (δ : ℝ) :=
  50 * ((1+δ) * pulseVolume v)

def Yield (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ δ : ℝ) (b : Calibrated)
    (P : Parameters) (u : ℝ → Space → Cell) :=
  16.398 < 17589 * released v Λ b P u 10 / preparation v δ

/-- One strictly positive relative radius works simultaneously for
all sufficiently large scales. No diagonal choice of radius is needed. -/
theorem margin (inner : (core v.R v.z).Nonempty)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (A K M : ℝ) {η : ℝ} (pe : 0 < η) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ Λ : ℝ in atTop, ∀ δ ∈ Icc (0:ℝ) σ,
      deviation v A K M δ Λ⁻¹ < η ∧
      16.398 * preparation v δ <
        17589 * (target v x y 10 - deviation v A K M δ Λ⁻¹) := by
  let E := fun z : ℝ × ℝ => deviation v A K M z.1 z.2
  let D := fun z : ℝ × ℝ => 16.398 * preparation v z.1
  let F := fun z : ℝ × ℝ => 17589 * (target v x y 10 - E z)
  have ec : Continuous E := by unfold E deviation; fun_prop
  have dc : Continuous D := by unfold D preparation; fun_prop
  have fc : Continuous F := by unfold F; fun_prop
  have ze : E (0,0) = 0 := by simp [E,deviation]
  have a : E (0,0) < η := ze.trans_lt pe
  have b : D (0,0) < F (0,0) := by
    unfold D F
    rw [ze,sub_zero]
    simpa only [preparation,add_zero,one_mul] using target_strict inner x y
  have j := (ec.continuousAt.eventually (gt_mem_nhds a)).and
    (dc.continuousAt.eventually_lt fc.continuousAt b)
  obtain ⟨q,pq,hq⟩ := Metric.eventually_nhds_iff.mp j
  refine ⟨q/2,half_pos pq,?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually (Metric.ball_mem_nhds (0:ℝ) pq)]
    with Λ hΛ δ hδ
  apply @hq (δ,Λ⁻¹)
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨by rw [Real.dist_eq,sub_zero,abs_of_nonneg hδ.1]; exact hδ.2.trans_lt (half_lt_self pq),
    hΛ⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
