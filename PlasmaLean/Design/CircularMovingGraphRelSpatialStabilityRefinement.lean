/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDecision

/-! # Measuring all labels with the vessel and resolved cuts fixed -/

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


variable {q' : Survey v W B d D Λ} {z : ℝ}

abbrev resolutionCut (Λ : ℝ) := resolution (SI.light*Λ)

/-- Below the resolution scale, the choice of measurable control
volumes may depend on the measured trace. The new survey is fixed
for the entire time interval, and the given geometry is preserved. -/
structure Refines (q q' : Survey v W B d D Λ) : Prop where
  vessel : q'.E = q.E
  grid : q'.k = q.k
  above : ∀ z ≥ resolutionCut Λ, q'.Z z = q.Z z

theorem Refines.geometry (h : Refines q q') :
    q'.tested.cuts.geometry = q.tested.cuts.geometry := by
  unfold Cuts.Nested.geometry
  simp only [h.vessel]

theorem resolution_mem (p : 1 ≤ SI.light*Λ) : resolutionCut Λ ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le p) _,
    Real.rpow_le_one_of_one_le_of_nonpos p (by norm_num)⟩

theorem Refines.band_sub (h : Refines q q') (p : 1 ≤ SI.light*Λ)
    (m : z ∈ Icc (0:ℝ) 1) :
    q'.band z ⊆ q.band z ∪ q.Z (resolutionCut Λ) := by
  have a := resolution_mem p
  have k : resolutionCut Λ ≤ min 1 (z + resolutionCut Λ) :=
    le_min a.2 (le_add_of_nonneg_left m.1)
  change q'.Z (min 1 (z + resolutionCut Λ)) \ q'.Z (max 0 (z - resolutionCut Λ)) ⊆
    (q.Z (min 1 (z + resolutionCut Λ)) \ q.Z (max 0 (z - resolutionCut Λ))) ∪ _
  rw [h.above _ k]
  rcases le_total (resolutionCut Λ) (max 0 (z-resolutionCut Λ)) with i|i
  · rw [h.above _ i]
    exact subset_union_left
  have j := q.tested.cuts.mono ⟨le_max_left _ _,i.trans a.2⟩ (Ioc_subset_Icc_self a) i
  exact fun x hx => or_iff_not_imp_right.mpr fun y => ⟨hx.1,mt (@j x) y⟩

theorem Refines.band_vol (h : Refines q q') (p : 1 ≤ SI.light*Λ)
    (m : z ∈ Icc (0:ℝ) 1) :
    volume.real (q'.band z) = volume.real (q.band z) := by
  have a := (resolution_mem p).1
  have lo : 0 ≤ max 0 (z-resolutionCut Λ) := le_max_left ..
  have hi : min 1 (z+resolutionCut Λ) ≤ 1 := min_le_left ..
  have j : max 0 (z-resolutionCut Λ) ≤ min 1 (z+resolutionCut Λ) := by
    rw [le_min_iff]
    constructor <;> apply max_le <;> linarith [m.1,m.2]
  exact (q'.tested.cuts.band lo j hi).trans (by rw [h.vessel]; exact (q.tested.cuts.band lo j hi).symm)

theorem Refines.small (h : Refines q q') (m : Small q x y u δ) : Small q' x y u δ := by
  unfold Small
  rw [h.vessel]
  exact m

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
