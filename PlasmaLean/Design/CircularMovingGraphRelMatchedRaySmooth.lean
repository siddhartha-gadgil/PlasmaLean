/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySlice

/-! # Smooth dependence on the full segment parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrands before changing either endpoint. -/
structure Localized (g : Space → Space → E) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry g)
  ends : ∃ L : Set Space, IsCompact L ∧ ∀ b y, y ∉ L → g b y = 0
  starts : ∃ K : Set Space, IsCompact K ∧ ∀ b y, b ∉ K → g b y = 0

variable {g : Space → Space → E}

theorem Localized.flip (a : Localized g) : Localized (Function.swap g) :=
  ⟨a.smooth.comp (contDiff_snd.prodMk contDiff_fst),
    a.starts.imp (fun _ h => ⟨h.1,fun b y => h.2 y b⟩),
    a.ends.imp (fun _ h => ⟨h.1,fun b y => h.2 y b⟩)⟩

theorem Localized.slice_smooth (a : Localized g) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => slice g p.1 p.2) {p | 0 < p.1} := by
  obtain ⟨L,cp,off⟩ := a.ends
  let f := fun (p : ℝ × Space) (y : Space) => (p.1⁻¹)^3 • g (base p.1 p.2 y) y
  have eq (p : ℝ × Space) : slice g p.1 p.2 = ∫ y in L, f p y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [off _ _ hy])).symm
  simp_rw [eq]
  refine ContDiffOn.parametric_integral (f := f) (isOpen_lt continuous_const continuous_fst)
    cp Subset.rfl ?_ cp.measure_lt_top.ne
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have pos : 0 < p.1.1 := hp.1
  have inv : ContDiffAt ℝ ∞ (fun x : (ℝ × Space) × Space => x.1.1⁻¹) p :=
    contDiffAt_fst.fst.inv pos.ne'
  have d : ContDiffAt ℝ ∞ (fun x : (ℝ × Space) × Space =>
      base x.1.1 x.1.2 x.2) p :=
    inv.smul (contDiffAt_fst.snd.sub ((contDiffAt_const.sub contDiffAt_fst.fst).smul
      contDiffAt_snd))
  exact (inv.pow 3).smul (a.smooth.contDiffAt.comp p (d.prodMk contDiffAt_snd))

theorem Localized.mix_smooth (a : Localized g) : ContDiff ℝ ∞ (mix g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have op : IsOpen {p : ℝ × Space | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  by_cases lt : p.1 < 1
  · have l := a.slice_smooth.contDiffAt
      (op.mem_nhds (show (1-p.1,p.2) ∈ _ from sub_pos.mpr lt))
    apply (l.comp p (show ContDiffAt ℝ ∞ (fun p : ℝ × Space => (1-p.1,p.2)) p from
      (contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (x := p) |>.eventually (gt_mem_nhds lt)]
      with q hq
    exact start g hq _
  have pos : 0 < p.1 := lt_of_lt_of_le zero_lt_one (le_of_not_gt lt)
  apply (a.flip.slice_smooth.contDiffAt (op.mem_nhds pos)).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds pos] with q hq
  exact finish g hq _

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
