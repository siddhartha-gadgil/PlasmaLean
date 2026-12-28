/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeTime

/-! # Nullity of times with a uniform one-sided response at small scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

/-- A property forcing a positive signal at every sufficiently small
scale holds only on a null set, if the signals are uniformly bounded
and their interval integrals have arbitrarily small upper bounds.
No measurability assumption on the property itself is needed. -/
theorem time_null {P : ℝ → Prop} {b d : ℝ} (pd : 0 < d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : ℝ → ℝ,
      Measurable F ∧ IntervalIntegrable F volume 0 10 ∧
      (∀ t ∈ Icc (0:ℝ) 10, b ≤ F t) ∧
      (∀ t ∈ Icc (0:ℝ) 10, P t → d ≤ F t) ∧
      ∀ a ∈ Icc (0:ℝ) 10, ∀ y ∈ Icc (0:ℝ) 10, a < y → (∫ t in a..y, F t) ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ¬ P t := by
  choose F m i l r w using fun n : ℕ => h (1/(n+1:ℝ)) (by positivity)
  let A := ⋂ n, {t | d ≤ F n t}
  have ma : MeasurableSet A :=
    MeasurableSet.iInter (fun n => measurableSet_le measurable_const (m n))
  let f (t : ℝ) := A.indicator (fun _ => d-b) t + b
  have j : IntervalIntegrable f volume 0 10 := by
    apply intervalIntegrable_iff.mpr
    exact ((integrableOn_const (C:=d-b) measure_Ioc_lt_top.ne).indicator ma).add
      (integrableOn_const measure_Ioc_lt_top.ne)
  have a (n t) (ht : t ∈ Icc (0:ℝ) 10) : f t ≤ F n t := by
    by_cases y : t ∈ A
    · unfold f
      rw [indicator_of_mem y,sub_add_cancel]
      exact mem_iInter.mp y n
    simp [f,y,l n t ht]
  have z : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), f t ≤ 0 := by
    apply ae_nonpos j
    intro x hx y hy xy
    have k : uIcc x y ⊆ uIcc (0:ℝ) 10 := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
      exact uIcc_subset_Icc hx hy
    by_contra! g
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt g
    have v := intervalIntegral.integral_mono_on xy.le (j.mono_set k) ((i n).mono_set k) (fun t ht =>
      a n t ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
    exact (not_lt_of_ge (v.trans (w n x hx y hy xy))) hn
  filter_upwards [z,ae_restrict_mem measurableSet_Icc] with t ht q p
  have u : t ∈ A := mem_iInter.mpr (fun n => r n t q p)
  simp [f,u,pd.not_ge] at ht

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
