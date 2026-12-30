/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCompare

/-! # A closed constraint throughout each positive lifetime and at zero-duration births -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {K : Set Gross.Tree.Kinetic.State}

theorem lifetime_inside (k : IsClosed K) (z : Book)
    (c : ContinuousOn (travel z) I)
    (l : 0 ≤ (z first).1) (r : (z last).1 ≤ 10) (p : (z first).1 < (z last).1)
    (n : (volume.restrict (Icc (z first).1 (z last).1 ∩ Ioc (0:ℝ) 10))
      (travel z ⁻¹' Kᶜ) = 0) :
    MapsTo (travel z) (Icc (z first).1 (z last).1) K := by
  let J := I ∩ travel z ⁻¹' K
  have d : IsClosed J := c.preimage_isClosed_of_isClosed isClosed_Icc k
  have v : Measurable (travel z) := recovered_meas.comp measurable_prodMk_left
  rw [Measure.restrict_apply (k.measurableSet.compl.preimage v)] at n
  have b : Ioo (z first).1 (z last).1 ⊆ J := by
    intro s j
    by_contra e
    have m := (isOpen_Ioo.inter d.isOpen_compl).measure_pos volume
      (show (Ioo (z first).1 (z last).1 ∩ Jᶜ).Nonempty from ⟨s,j,e⟩)
    refine m.ne' (measure_mono_null ?_ n)
    rintro t ⟨h,u⟩
    have o := Ioo_subset_Icc_self h
    have i := Icc_subset_Icc l r o
    exact ⟨fun f => u ⟨i,f⟩,o,lt_of_le_of_lt l h.1,i.2⟩
  intro t j
  rw [← closure_Ioo p.ne] at j
  exact (closure_minimal b d j).2

/-- A closed constraint imposed on the incoming and occupation measures
holds along almost every history at every active time. The entry
condition covers zero-duration histories, which occupation misses. -/
theorem throughout (reg : Cuts.Regular D) (g : Gross.Tree.Kinetic.Process D y i P)
    (k : IsClosed K)
    (b : ∀ᵐ s ∂incoming D y i 0 10, s ∈ K)
    (o : ∀ᵐ s ∂occupied D y i 0 10, s ∈ K) :
    ∀ᵐ z ∂P, MapsTo (travel z) (Icc (z first).1 (z last).1) K := by
  rw [Gross.Tree.Kinetic.incoming,← g.entries] at b
  have j := (ae_map_iff (measurable_pi_apply first).aemeasurable k.measurableSet).mp b
  let F := Kᶜ.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞)
  have m : Measurable F := measurable_const.indicator k.measurableSet.compl
  have n : (∫⁻ z, SurfaceExit.accrued F (Ioc (0:ℝ) 10) z ∂P) = 0 := by
    rw [SurfaceExit.occupation g measurableSet_Ioc Ioc_subset_Icc_self m,
      ← Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg y i m]
    unfold F
    rw [lintegral_indicator_one k.measurableSet.compl]
    exact ae_iff.mp o
  filter_upwards [g.histories,j,(lintegral_eq_zero_iff
    (SurfaceExit.accrued_meas m)).mp n] with z h w v
  have u (s : Stamp) : (z s).1 ∈ I := by
    rw [← h.2.1]
    exact (h.2.2.2.2.2.1 _ s.property).1
  rcases h.2.2.1.eq_or_lt with t|t
  · intro s a
    have e : s = (z first).1 := (a.2.trans t.ge).antisymm a.1
    rw [e,h.2.2.2.1 _ ⟨(u first).1,le_rfl⟩]
    exact w
  refine lifetime_inside k z h.1 (u first).1 (u last).2 t ?_
  have q : Measurable (travel z) := recovered_meas.comp measurable_prodMk_left
  rw [← lintegral_indicator_one (k.measurableSet.compl.preimage q)]
  refine Eq.trans (lintegral_congr ?_) v
  intro s
  by_cases b : travel z s ∈ K <;> simp [F,b]

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
