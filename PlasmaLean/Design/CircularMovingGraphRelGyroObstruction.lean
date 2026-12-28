/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroBook

/-! # Excluding the optically thin pulse even with almost-everywhere balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Gyro


open Kernel

variable {a : Preparation} {c N B t : ℝ} (z : Zone a c N)

/-- Keeping all the trajectories would require strictly positive extra
heat on an initial interval for every escaping law above the threshold. -/
theorem heat :
    ∃ d : ℝ, d ∈ Ioc (0:ℝ) 10 ∧ ∀ t ∈ Ioo 0 d, ∀ (B : ℝ) (f X H : ℝ → ℝ),
      3.7 ≤ f t*B^2 → 0 ≤ X t → Balance z (loss z.control B f) X H t → 0.01 < H t := by
  obtain ⟨d,p,w⟩ := window z.control
  refine ⟨d,p,?_⟩
  intro t h B f X H s r v
  have j : t ∈ Ioo (0:ℝ) 10 := ⟨h.1,h.2.trans_le p.2⟩
  have m := excess z.control (f:=f) (Ioo_subset_Icc_self j) (w _ h) s
  linarith only [m,r,required z j v]

/-- Rates are per initial electron. Both the threshold and the
differential law may have exceptional sets of times of measure zero. -/
theorem obstruction {f X H : ℝ → ℝ}
    (large : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), 3.7 ≤ f t*B^2)
    (budget : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), 0 ≤ X t ∧ H t ≤ 0.01) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), Balance z (loss z.control B f) X H t := by
  intro law
  obtain ⟨d,p,w⟩ := heat z
  have sub : Ioo 0 d ⊆ Ioo (0:ℝ) 10 := Ioo_subset_Ioo_right p.2
  have pos : volume (Ioo 0 d) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr p.1)).ne'
  obtain ⟨t,h,s,⟨r,v⟩,e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_restrict_of_ae_restrict_of_subset sub (large.and (budget.and law)))
  exact (w t h B f X H s r e).not_ge v

theorem transparent (h : 3.7 ≤ B^2) (X : ℝ → ℝ) (p : ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ X t) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      Balance z (loss z.control B (fun _ => 1)) X (fun _ => 0) t := by
  apply obstruction
  · exact Filter.Eventually.of_forall fun _ => by simpa only [one_mul] using h
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨p _ (Ioo_subset_Icc_self ht),by norm_num⟩

end Gyro
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
