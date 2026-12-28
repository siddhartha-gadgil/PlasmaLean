/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCap

/-! # All right and left velocities stay in the cap image -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {P₀ : ℝ → Prop} {r s : ℝ}

theorem frequently_right (e : ∀ᵐ x ∂volume.restrict (Icc r s), P₀ x)
    (g : t ∈ Ico r s) : ∃ᶠ x in 𝓝[>] t, P₀ x := by
  intro f
  obtain ⟨b,k,q⟩ := (nhdsGT_basis_of_exists_gt (exists_gt t)).eventually_iff.mp f
  have m := isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr (lt_min k g.2))
  obtain ⟨x,⟨l,w⟩,h⟩ := ((frequently_ae_mem_iff.mpr m).and_eventually
    ((ae_restrict_iff' measurableSet_Icc).mp e)).exists
  exact q ⟨l,w.trans_le (min_le_left _ _)⟩
    (h ⟨g.1.trans l.le,w.le.trans (min_le_right _ _)⟩)

theorem frequently_left (e : ∀ᵐ x ∂volume.restrict (Icc r s), P₀ x)
    (g : t ∈ Ioc r s) : ∃ᶠ x in 𝓝[<] t, P₀ x := by
  intro f
  obtain ⟨a,k,q⟩ := (nhdsLT_basis_of_exists_lt (exists_lt t)).eventually_iff.mp f
  have m := isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr (max_lt k g.1))
  obtain ⟨x,⟨l,w⟩,h⟩ := ((frequently_ae_mem_iff.mpr m).and_eventually
    ((ae_restrict_iff' measurableSet_Icc).mp e)).exists
  exact q ⟨(le_max_left _ _).trans_lt l,w⟩
    (h ⟨(le_max_right _ _).trans l.le,w.le.trans g.2⟩)

theorem outgoing_outside {u : Tree.Path D} (p : t ∉ Ico (birth u) (death u)) :
    outgoing (walk u) t = 0 := by
  apply sample_out
  apply tendsto_const_nhds.congr'
  by_cases z : t < birth u
  · filter_upwards [Ioo_mem_nhdsGT z] with x l
    rw [slope_def_module,u.motion.waiting t z.le,u.motion.waiting x l.2.le,sub_self,smul_zero]
  have w : death u ≤ t := le_of_not_gt fun k => p ⟨le_of_not_gt z,k⟩
  filter_upwards [self_mem_nhdsWithin] with x l
  rw [slope_def_module,u.motion.removed t w,u.motion.removed x (w.trans (le_of_lt l)),
    sub_self,smul_zero]

theorem Microscopic.live_speed (p : Microscopic D y i h R) :
    ∀ᵐ u ∂R, ∀ᵐ t ∂volume.restrict (Icc (birth u) (death u)),
      outgoing (walk u) t ∈ speedSet y i := by
  filter_upwards [p.cap,p.kinematics] with u b k
  filter_upwards [b,k] with t m w
  exact ⟨_,m,(sample_out (w.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t))).symm⟩

theorem RegularPaths.speeds (p : RegularPaths D y i h R) :
    ∀ᵐ u ∂R, ∀ t, outgoing (walk u) t ∈ speedSet y i ∧
      incoming (walk u) t ∈ speedSet y i := by
  filter_upwards [p.regular,p.live_speed] with u k l
  have b (t : ℝ) : outgoing (walk u) t ∈ speedSet y i := by
    by_cases e : t ∈ Ico (birth u) (death u)
    · exact (speedSet_closed y i).mem_of_frequently_of_tendsto (frequently_right l e)
        (k.cadlag.isRightContinuous t)
    rw [outgoing_outside e]
    exact zero_mem_speedSet y i
  exact fun t => ⟨b t,(speedSet_closed y i).mem_of_tendsto (k.limit t)
    (Eventually.of_forall b)⟩


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
