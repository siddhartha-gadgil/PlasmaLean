/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRenewal

/-! # Strict time advance excludes all stationary residual mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable [IsMarkovKernel K]

/-- Two comparable time distributions with the later one dominating
the earlier on every lower cut cannot be strictly ordered on any
nonzero finite mass. No bound or separation in time is required. -/
theorem no_cycle [IsFiniteMeasure μ] {f g : Y → ℝ} (a : Measurable f) (b : Measurable g)
    (h : ∀ᵐ y ∂μ, f y < g y) (l : μ.map f ≤ μ.map g) : μ = 0 := by
  have p (q : ℚ) : {y | g y < q} =ᵐ[μ] {y | f y < q} := by
    have w := l (Iio (q:ℝ))
    rw [Measure.map_apply a measurableSet_Iio,Measure.map_apply b measurableSet_Iio] at w
    exact ae_eq_of_ae_subset_of_measure_ge (h.mono
      (fun y hy k => lt_trans hy k)) w (measurableSet_lt b measurable_const).nullMeasurableSet
        (measure_ne_top _ _)
  by_contra m
  have : NeZero μ := ⟨m⟩
  obtain ⟨y,k,j⟩ := (h.and (ae_all_iff.mpr p)).exists
  obtain ⟨q,hq,r⟩ := exists_rat_btwn k
  have z : g y < q := (j q).mpr hq
  exact r.not_gt z

theorem vanishing [IsFiniteMeasure ν] (w : step e K ν = ν)
    (m : Measurable e) {T : Z → ℝ} (t : Measurable T)
    (h : ∀ᵐ p ∂ν ⊗ₘ K, T p.1 < T (e p.2.1)) : ν = 0 := by
  have q : ν ≤ ((ν ⊗ₘ K).snd.fst).map e :=
    w.symm.trans_le (Measure.map_mono (Measure.fst_mono Measure.restrict_le_self) m)
  have z : ν ⊗ₘ K = 0 := by
    apply no_cycle (t.comp measurable_fst)
      (t.comp (m.comp (measurable_fst.comp measurable_snd))) h
    rw [← Measure.map_map t measurable_fst,
      ← Measure.map_map t (m.comp (measurable_fst.comp measurable_snd)),
      ← Measure.map_map m (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd,
      ← Measure.fst,Measure.fst_compProd]
    exact Measure.map_mono q t
  exact (Measure.fst_compProd ν K).symm.trans (by rw [z]; simp)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
