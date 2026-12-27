/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinPath

/-! # Strong error calculus on compact spacetime cylinders -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure SmallL1 (μ : Measure Ω) (f : ℕ → Ω → ℝ) : Prop where
  finite : ∀ n, Integrable (f n) μ
  limit : Tendsto (fun n => ∫ z, |f n z| ∂μ) atTop (𝓝 0)

namespace SmallL1

variable {u v : ℕ → Ω → ℝ}

theorem of_square [IsFiniteMeasure μ] (a : ∀ n, MemLp (u n) 2 μ)
    (l : Tendsto (fun n => ∫ z, |u n z|^2 ∂μ) atTop (𝓝 0)) : SmallL1 μ u := by
  refine ⟨fun n => (a n).integrable (by norm_num),?_⟩
  have t := (l.mul_const (∫ _ : Ω, (1:ℝ)^2 ∂μ)).sqrt
  rw [zero_mul,sqrt_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => integral_nonneg fun _ => abs_nonneg _)
  intro n
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (a n).abs (memLp_const (1:ℝ))
  simp only [Pi.abs_apply,mul_one] at h
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt h))

theorem add (h : SmallL1 μ u) (g : SmallL1 μ v) :
    SmallL1 μ (fun n z => u n z + v n z) := by
  have t := h.limit.add g.limit
  rw [add_zero] at t
  refine ⟨fun n => (h.finite n).add (g.finite n),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => integral_nonneg fun _ => abs_nonneg _)
  intro n
  have p := h.finite n
  have q := g.finite n
  dsimp only
  rw [← integral_add p.abs q.abs]
  exact integral_mono (p.add q).abs (p.abs.add q.abs) fun _ => abs_add_le _ _

theorem sum {ι : Type} (s : Finset ι) {U : ι → ℕ → Ω → ℝ}
    (a : ∀ i, SmallL1 μ (U i)) : SmallL1 μ (fun n z => ∑ i ∈ s, U i n z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => by simp,by simp⟩
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (a i).add ih

theorem congr (h : SmallL1 μ u) (e : ∀ n, u n =ᵐ[μ] v n) : SmallL1 μ v :=
  ⟨fun n => (h.finite n).congr (e n),h.limit.congr fun n =>
    integral_congr_ae ((e n).mono fun _ a => congrArg abs a)⟩

end SmallL1

variable {T : ℝ} {K : Set Y} {F : ℕ → ℝ → Y → ℝ}

theorem small (k : IsCompact K) (f : ∀ n, Confined T (F n))
    (l : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ y in K, |F n t y|) atTop (𝓝 0)) :
    SmallL1 (zone T K) (fun n => Function.uncurry (F n)) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  have i (n) := (zone_lp k (f n)).integrable (by norm_num)
  exact ⟨i,l.congr fun n => (integral_prod _ (i n).abs).symm⟩

theorem smaller (k : IsCompact K) (f : ∀ n, Confined T (F n))
    (l : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ y in K, |F n t y|^2) atTop (𝓝 0)) :
    SmallL1 (zone T K) (fun n => Function.uncurry (F n)) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  apply SmallL1.of_square (fun n => zone_lp k (f n))
  refine l.congr fun n => ?_
  have g := ((f n).through continuous_abs).pow 2
  exact (integral_prod _ ((zone_lp k g).integrable (by norm_num))).symm

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
