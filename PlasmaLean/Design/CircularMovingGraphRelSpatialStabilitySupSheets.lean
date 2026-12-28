/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAllSweeps

/-! # Fixed sheet layers for arbitrary physical detectors -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- Physical neighbourhoods of the two interfaces, independent of any cut. -/
def sheets (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) :=
  Dilation.back SI.light ⁻¹' (cthickening 14 (frontier (scaledInner v Λ)) ∪
    cthickening 14 (frontier (scaledOuter v Λ)))

theorem sheets_meas : MeasurableSet (sheets v Λ) := by
  exact (isClosed_cthickening.union isClosed_cthickening).measurableSet.preimage
    (show Measurable (Dilation.back SI.light) by unfold Dilation.back; fun_prop)

private theorem scaled_bd (p : 0 < Λ) (bd : Bornology.IsBounded B) :
    Bornology.IsBounded (Dilation.back Λ ⁻¹' B) := by
  rw [← Dilation.scaled_region p]
  exact (bd.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => Λ • x))).isBounded.subset (image_mono subset_closure)

theorem sheets_cost (v : TraceVacuum l j A₀ B₀ D₀ E₀) :
    ∃ K ≥ 0, ∀ {Λ : ℝ}, 15 ≤ Λ → volume (sheets v Λ) ≠ ⊤ ∧
      volume.real (sheets v Λ) ≤ K*(SI.light*Λ)^2 := by
  have i := regular_core v.dom.inner v.dom.ci
  have o := regular_core v.dom.outer v.dom.co
  obtain ⟨A,h⟩ := tube_of_regular i
  obtain ⟨B,k⟩ := tube_of_regular o
  have p := Spatial.light_pos
  have a := h.nonneg
  have b := k.nonneg
  refine ⟨SI.light*(A*15+B*15),by positivity,?_⟩
  intro Λ pl
  have l : 0 < Λ := by linarith
  constructor
  · exact (scaled_bd p ((((scaled_bd l i.bd).closure.subset frontier_subset_closure).cthickening).union
      (((scaled_bd l o.bd).closure.subset frontier_subset_closure).cthickening))).measure_lt_top.ne
  unfold sheets
  rw [Dilation.volume_scale p (isClosed_cthickening.union isClosed_cthickening).measurableSet]
  have m := (measureReal_union_le ..).trans (add_le_add (h.cost i.bd pl) (k.cost o.bd pl))
  refine (mul_le_mul_of_nonneg_left m (pow_pos p 3).le).trans_eq ?_
  ring

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
