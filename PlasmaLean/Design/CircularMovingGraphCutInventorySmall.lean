/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutInventory

/-! # Uniform inventory errors from a protected core and a thin boundary layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain
variable {A O W B E : Set Space} {c C M L : ℝ} {U : ℝ → Set Space}

variable {bad : Set Space} {r ε : ℝ}

theorem Nested.large_count (n : Nested A O E B U) (hr : r ∈ Icc (0:ℝ) 1)
    (large : volume.real A / 2 ≤ r * volume.real E) :
    10^20*(volume.real A / 2) ≤ n.geometry.count r := by
  rw [Geometry.count,(n.design_counts hr).1,(n.design_counts hr).2]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_nonneg (by norm_num) measureReal_nonneg)
  have i : U n.geometry.θ = A := n.first
  rcases le_total r n.geometry.θ with h|h
  · rw [inter_eq_self_of_subset_left ((n.mono hr n.first_mem h).trans i.subset),n.size _ hr]
    exact large
  rw [inter_eq_self_of_subset_right (i.symm.subset.trans (n.mono n.first_mem hr h))]
  linarith only [n.inner]

theorem Nested.at_occupied (n : Nested A O E B U) :
    10^20*(volume.real A / 2) ≤ n.geometry.count (occupied O E) := by
  apply n.large_count n.occupied_cut
  rw [occupied,div_mul_cancel₀ _ (show volume.real E ≠ 0 from n.geometry.pos.ne')]
  linarith only [n.inner,n.middle]

structure SmallLayer (n : Nested A O E B U) (bad : Set Space) (M ε : ℝ) : Prop where
  count : ∀ r ∈ Ioc (0:ℝ) 1, 2*M*volume.real (U r ∩ (bad ∪ Oᶜ)) ≤ ε*n.geometry.count r
  power : 2*M*volume.real (E ∩ bad) ≤ ε*n.geometry.count (occupied O E)

theorem Nested.small_layer (n : Nested A O E B U) (pm : 0 ≤ M) (pe : 0 ≤ ε)
    (fin : volume bad ≠ ⊤) (away : Disjoint B bad)
    (small : 2*M*(volume.real bad + volume.real (E \ O)) ≤ ε*(10^20*(volume.real A / 2))) :
    SmallLayer n bad M ε := by
  constructor
  · intro r hr
    have h := Ioc_subset_Icc_self hr
    by_cases s : r * volume.real E ≤ volume.real A / 2
    · have y : r ≤ occupied O E :=
        (le_div_iff₀ (show 0 < volume.real E from n.geometry.pos)).mpr
          (by linarith only [n.inner,n.middle,s])
      have u := (n.mono h n.occupied_cut y).trans n.second.subset
      have d := Set.disjoint_left.mp (away.mono_left (n.small r h s))
      have z : U r ∩ (bad ∪ Oᶜ) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨hx,hb|ho⟩
        · exact d hx hb
        · exact ho (u hx)
      rw [z,measureReal_empty,mul_zero]
      exact mul_nonneg pe (design_count_pos n.geometry hr).le
    refine le_trans ?_ (small.trans (mul_le_mul_of_nonneg_left
      (n.large_count h (le_of_not_ge s)) pe))
    rw [inter_union_distrib_left,← sdiff_eq]
    exact mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_mono inter_subset_right fin)
        (measureReal_mono (sdiff_subset_sdiff (n.sub_E h) Subset.rfl)
          (measure_ne_top_of_subset sdiff_subset n.reg_E.bd.measure_lt_top.ne)))) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left
    ((measureReal_mono inter_subset_right fin).trans (le_add_of_nonneg_right measureReal_nonneg))
    (by positivity)) (small.trans (mul_le_mul_of_nonneg_left n.at_occupied pe))

theorem eventual_small_layer (a : Regular A) (o : Regular O)
    (pa : 0 < volume.real A) (pm : 0 ≤ M) (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ E U, ∀ n : Observes A O W B c C L E U,
    ∀ bad, volume bad ≠ ⊤ → volume.real bad ≤ M*L^2 → Disjoint (Dilation.back L ⁻¹' B) bad →
      SmallLayer n.cuts bad M ε := by
  have h : Tendsto (fun L : ℝ => 2*M*(M*L⁻¹ + volume.real O * increment L)) atTop (𝓝 0) := by
    simpa only [increment,mul_zero,add_zero] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul M).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul
          (volume.real O))).const_mul (2*M)
  filter_upwards [eventually_gt_atTop 0,h.eventually
    (gt_mem_nhds (by positivity : 0 < ε*(10^20*(volume.real A/2))))] with L pl y
  intro E U n bad fin size away
  apply n.cuts.small_layer pm pe.le fin away
  rw [measureReal_sdiff n.cuts.sub_O n.cuts.reg_O.op.measurableSet
    n.cuts.reg_E.bd.measure_lt_top.ne,n.volume_eq,
    Dilation.volume_scale pl o.op.measurableSet,Dilation.volume_scale pl a.op.measurableSet]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left size _) (by positivity)) ?_
  have z := mul_le_mul_of_nonneg_right y.le (pow_pos pl 3).le
  field_simp at z
  linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg L)]

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
