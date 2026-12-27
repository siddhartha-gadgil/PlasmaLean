/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTerms

/-! # Truncating the exact comparison at a common observation time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

variable {A : ℝ}

/-- The comparison is made strictly before the limiting stop. -/
structure Probe (A : ℝ) (φ : Weight) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (φ i)
  compact : ∀ i, HasCompactSupport (φ i)
  pos : ∀ t, 0 < t → ∀ i y, 0 ≤ φ i (t,y)
  top : ∀ t, A ≤ t → ∀ i y, φ i (t,y) = 0

namespace Probe

variable (r : Probe A φ)
include r

theorem first (i : Fin 6) : ContDiff ℝ 1 (φ i) := (r.smooth i).of_le (by norm_num)

theorem test : Test φ := ⟨fun i => (r.smooth i).continuous,r.compact⟩

theorem end_moment (c : Space) (t : ℝ) (l : A ≤ t) (y : Total) :
    moment (offsetTest c φ) t y = 0 := by
  simp [moment,eval,offsetTest,r.top t l]

theorem end_jump (c : Space) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (t : ℝ) (l : A ≤ t)
    (y : Total) : moment (jumpWeight rate δ (offsetTest c φ)) t y = 0 := by
  simp [moment,eval,jumpWeight,offsetTest,r.top t l,AngleTest.operator]

theorem end_stream (c : Space) (m q : Fin 6 → ℝ) (D H : Flight.Field)
    (t : ℝ) (l : A < t) (y : Total) :
    moment (stream m q D H (offsetTest c φ)) t y = 0 := by
  have e (i) (x : Point) : fderiv ℝ (offsetTest c φ i) (t,x) = 0 := by
    have h : offsetTest c φ i =ᶠ[𝓝 (t,x)] (fun _ => 0) := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds l)] with z hz
      exact r.top _ hz.le _ _
    rw [h.fderiv_eq]
    simp
  simp [moment,eval,stream,e]

end Probe

theorem cut {d g : ℝ → ℝ} (l : A ≤ T) (p : 0 ≤ A)
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 A), d t = g t) (z : ∀ t, A < t → d t = 0) :
    (∫ t in (0:ℝ)..T, d t) = ∫ t in Ioc 0 A, g t := by
  rw [intervalIntegral.integral_of_le (p.trans l),← integral_congr_ae e,
    show Ioc 0 A = Ioc 0 T ∩ Iic A by rw [Ioc_inter_Iic,min_eq_right l],
    ← setIntegral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Iic A
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,z _ (lt_of_not_ge h)]

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
