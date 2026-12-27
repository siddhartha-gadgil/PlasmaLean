/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceRate

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem Test.density_cont (w : Test φ) : Continuous w.density := by
  let A := fun i : Fin 6 => fun z : ℝ × Point => (z.2.1,i,z.2.2)
  have ca (i) : Continuous (A i) := by unfold A; fun_prop
  let K := ⋃ i, A i '' tsupport (φ i)
  have cp : IsCompact K := isCompact_iUnion fun i => (w.supp i).isCompact.image (ca i)
  obtain ⟨C,b⟩ := w.bound
  have m (t : ℝ) (z : Phase) : ‖eval φ t z‖ ≤ K.indicator (fun _ => C) z := by
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      simpa only [Complex.norm_real] using b t z
    have q : eval φ t z = 0 := by
      by_contra k
      exact h (mem_iUnion.mpr ⟨z.2.1,(t,z.1,z.2.2),subset_tsupport _ k,rfl⟩)
    rw [indicator_of_notMem h,q,norm_zero]
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have i : IntegrableOn (fun _ => C) K ν := integrableOn_const cp.measure_lt_top.ne
  have j := i.integrable_indicator cp.measurableSet
  have l : Tendsto (fun s => ∫ z, ‖eval φ s z - eval φ t z‖ ∂ν) (𝓝 t)
      (𝓝 (∫ _z, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => ((w.eval_cont s).sub (w.eval_cont t)).norm.aestronglyMeasurable)
      ?_ (j.add j) ?_
    · exact Eventually.of_forall fun s => ae_of_all _ fun z =>
        (norm_norm _).le.trans ((norm_sub_le _ _).trans (add_le_add (m _ _) (m _ _)))
    filter_upwards with z
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      (((w.cont z.2.1).comp (continuous_id.prodMk continuous_const)).tendsto t)
  rw [integral_zero] at l
  refine l.congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [w.density_ae s,w.density_ae t,Lp.coeFn_sub (w.density s) (w.density t)]
    with z a b e
  rw [e,Pi.sub_apply,a,b]

theorem rate_integrate {Y X : ℝ → ℝ} (p : 0 ≤ T) (c : Continuous Y)
    (k : Continuous X) (d : ∀ t ∈ Ioo 0 T, ∃ Z, HasDerivAt Y Z t ∧ Z ≤ X t) :
    Y T ≤ Y 0 + ∫ s in (0:ℝ)..T, X s := by
  let F := fun t => Y t - ∫ s in (0:ℝ)..t, X s
  have u : Continuous F := c.sub (intervalIntegral.continuous_primitive
    (fun _ _ => k.intervalIntegrable _ _) 0)
  have g (t) (ht : t ∈ interior (Icc 0 T)) : DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨Z,h,b⟩ := d t ht
    have y := h.sub (intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable (μ:=volume) 0 t)
      k.stronglyMeasurable.stronglyMeasurableAtFilter k.continuousAt)
    exact ⟨y.differentiableAt,y.deriv.trans_le (sub_nonpos.mpr b)⟩
  have r := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) u.continuousOn
    (fun t h => (g t h).1.differentiableWithinAt) (fun t h => (g t h).2)
    (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
  simpa only [F,intervalIntegral.integral_same,sub_zero,sub_le_iff_le_add] using r

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
