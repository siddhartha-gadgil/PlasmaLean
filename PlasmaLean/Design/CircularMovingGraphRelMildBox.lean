/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFeedback

/-! # Closed convex bounds on the phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open scoped ENNReal

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {r : ℝ≥0∞}
  {u v : Lp ℝ r μ} {M N c : ℝ}

def Box (M : ℝ) (u : Lp ℝ r μ) : Prop := ∀ᵐ z ∂μ, u z ∈ Icc 0 M

theorem Box.add (h : Box M u) (g : Box N v) : Box (M+N) (u+v) := by
  filter_upwards [Lp.coeFn_add u v,h,g] with z e a b
  rw [e,Pi.add_apply]
  exact ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩

theorem Box.smul (h : Box M u) (g : 0 ≤ c) : Box (c*M) (c • u) := by
  filter_upwards [Lp.coeFn_smul c u,h] with z e a
  rw [e,Pi.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg g a.1,mul_le_mul_of_nonneg_left a.2 g⟩

theorem Box.mono (h : Box M u) (g : M ≤ N) : Box N u :=
  Eventually.mono h (fun _ j => ⟨j.1,j.2.trans g⟩)

def cone (r : ℝ≥0∞) (μ : Measure A) := {z : ℝ × Lp ℝ r μ | Box z.1 z.2}

theorem cone_convex : Convex ℝ (cone r μ) := by
  intro a ha b hb x y hx hy _
  exact Box.add (Box.smul ha hx) (Box.smul hb hy)

variable [Fact (1 ≤ r)]

theorem cone_closed : IsClosed (cone r μ) := by
  refine IsSeqClosed.isClosed ?_
  intro a b q l
  have t : Tendsto (fun i => (a i).2) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp l
  obtain ⟨n,i,g⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  have w : ∀ᵐ z ∂μ, ∀ j, (a (n j)).2 z ∈ Icc 0 (a (n j)).1 :=
    ae_all_iff.mpr fun j => q _
  have d : Tendsto (fun j => (a (n j)).1) atTop (𝓝 b.1) :=
    ((continuous_fst.tendsto b).comp l).comp i.tendsto_atTop
  show Box b.1 b.2
  filter_upwards [w,g] with z h k
  exact ⟨ge_of_tendsto' k (fun j => (h j).1),
    le_of_tendsto_of_tendsto' k d (fun j => (h j).2)⟩

theorem integral_box {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → Lp ℝ r μ} {b : Y → ℝ} (d : Integrable f ν) (c : Integrable b ν)
    (h : ∀ᵐ y ∂ν, Box (b y) (f y)) :
    Box (∫ y, b y ∂ν) (∫ y, f y ∂ν) := by
  by_cases n : ν = 0
  · rw [n,integral_zero_measure,integral_zero_measure]
    filter_upwards [Lp.coeFn_zero ℝ r μ] with z e
    rw [e]
    exact ⟨le_rfl,le_rfl⟩
  let : NeZero ν := ⟨n⟩
  have a : (⨍ y, (b y, f y) ∂ν) ∈ cone r μ :=
    Convex.average_mem (μ := ν) (f := fun y => (b y,f y))
      (cone_convex (r := r) (μ := μ)) cone_closed h (c.prodMk d)
  have v : ν.real univ ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr n,measure_ne_top _ _⟩
  rw [average_eq,integral_pair c d] at a
  have x : ν.real univ • ((ν.real univ)⁻¹ • (∫ y, b y ∂ν, ∫ y, f y ∂ν)) ∈ cone r μ :=
    Box.smul (M := (ν.real univ)⁻¹ * (∫ y, b y ∂ν))
      (u := (ν.real univ)⁻¹ • (∫ y, f y ∂ν)) a (measureReal_nonneg (μ := ν) (s := univ))
  rw [smul_inv_smul₀ v] at x
  exact x

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
