/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTransfer

/-! # Closed convex local essential supremum bounds -/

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

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


variable {x y : Total} {A B : ℝ} {Z : Set Space}

/-- An essential supremum only over a selected spatial region.
No restriction is imposed on speeds in this definition. -/
def LocalBound (Z : Set Space) (A : ℝ) (x : Total) :=
  ∀ᵐ z ∂ν, z.1 ∈ Z → |x z| ≤ A

theorem LocalBound.mono (h : LocalBound Z A x) (k : A ≤ B) : LocalBound Z B x :=
  Filter.Eventually.mono h fun _ j m => (j m).trans k

theorem LocalBound.add (h : LocalBound Z A x) (j : LocalBound Z B y) :
    LocalBound Z (A+B) (x+y) := by
  filter_upwards [h,j,Lp.coeFn_add x y] with z a b e hz
  rw [e,Pi.add_apply]
  exact (abs_add_le ..).trans (add_le_add (a hz) (b hz))

theorem LocalBound.smul {c : ℝ} (h : LocalBound Z A x) (p : 0 ≤ c) :
    LocalBound Z (c*A) (c • x) := by
  filter_upwards [h,Lp.coeFn_smul c x] with z a e hz
  rw [e,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg p]
  exact mul_le_mul_of_nonneg_left (a hz) p

private def region (Z : Set Space) := {v : ℝ × Total | LocalBound Z v.1 v.2}

private theorem convex (Z : Set Space) : Convex ℝ (region Z) := by
  intro a ha b hb x y hx hy _
  exact LocalBound.add (LocalBound.smul ha hx) (LocalBound.smul hb hy)

private theorem closed (Z : Set Space) : IsClosed (region Z) := by
  refine IsSeqClosed.isClosed ?_
  intro a b q l
  have t : Tendsto (fun i => (a i).2) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp l
  obtain ⟨n,i,g⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  have w : ∀ᵐ z ∂ν, ∀ j, z.1 ∈ Z → |(a (n j)).2 z| ≤ (a (n j)).1 :=
    ae_all_iff.mpr fun j => q _
  have d : Tendsto (fun j => (a (n j)).1) atTop (𝓝 b.1) :=
    ((continuous_fst.tendsto b).comp l).comp i.tendsto_atTop
  show LocalBound Z b.1 b.2
  filter_upwards [w,g] with z h k j
  exact le_of_tendsto_of_tendsto' k.abs d (fun n => h n j)

theorem integral_bound {Y : Type*} [MeasurableSpace Y] {σ : Measure Y} [IsFiniteMeasure σ]
    {f : Y → Total} {b : Y → ℝ} (d : Integrable f σ) (c : Integrable b σ)
    (h : ∀ᵐ y ∂σ, LocalBound Z (b y) (f y)) :
    LocalBound Z (∫ y, b y ∂σ) (∫ y, f y ∂σ) := by
  by_cases n : σ = 0
  · rw [n,integral_zero_measure,integral_zero_measure]
    filter_upwards [Lp.coeFn_zero ℝ 1 ν] with z e _
    rw [e,Pi.zero_apply,abs_zero]
  let : NeZero σ := ⟨n⟩
  have a : (⨍ y, (b y, f y) ∂σ) ∈ region Z :=
    Convex.average_mem (μ := σ) (f := fun y => (b y,f y))
      (convex Z) (closed Z) h (c.prodMk d)
  have v : σ.real univ ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr n,measure_ne_top _ _⟩
  rw [MeasureTheory.average_eq,integral_pair c d] at a
  have x : σ.real univ • ((σ.real univ)⁻¹ • (∫ y, b y ∂σ, ∫ y, f y ∂σ)) ∈ region Z :=
    LocalBound.smul (A := (σ.real univ)⁻¹ * (∫ y, b y ∂σ))
      (x := (σ.real univ)⁻¹ • (∫ y, f y ∂σ)) a (measureReal_nonneg (μ := σ) (s := univ))
  rw [smul_inv_smul₀ v] at x
  exact x

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
