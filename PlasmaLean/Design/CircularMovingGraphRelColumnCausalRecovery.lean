/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalProfile

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff
variable {T : ℝ} {S : Set Y} {U : ℕ → ℝ → Y → ℝ} {F : ℝ → Y → ℝ}
    {X : Y → ℝ} {κ : ℕ → ℝ}

/-- Convergence in the space-time integral norm on a spatial patch. -/
structure Recovers (T : ℝ) (S : Set Y) (U : ℕ → ℝ → Y → ℝ) (F : ℝ → Y → ℝ) : Prop where
  approx : ∀ n, IntegrableOn (Function.uncurry (U n)) (Ioc 0 T ×ˢ S)
  target : IntegrableOn (Function.uncurry F) (Ioc 0 T ×ˢ S)
  limit : Tendsto (fun n => ∫ z in Ioc 0 T ×ˢ S, ‖U n z.1 z.2 - F z.1 z.2‖) atTop (𝓝 0)

theorem smooth_bound {x M k : ℝ} {f : ℝ → ℝ} (p : 0 < k) (t : ℝ)
    (b : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ M) (c : ‖x‖ ≤ M) :
    ‖smooth T x f k t‖ ≤ M := by
  have g : Integrable (fun s => M * bump k (t-k-s)) :=
    (((bump_smooth k).continuous.integrable_of_hasCompactSupport (bump_compact p)).comp_sub_left
      (t-k)).const_mul M
  refine (norm_integral_le_integral_norm _).trans ?_
  suffices h : (∫ s, ‖extend T x f s * atCenter k (t-k) s‖) ≤
      ∫ s, M * bump k (t-k-s) by
    rwa [integral_const_mul,integral_sub_left_eq_self,bump_integral p,mul_one] at h
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) g (ae_of_all _ fun s => ?_)
  simp only [atCenter,norm_mul,Real.norm_of_nonneg (bump_nonneg p _)]
  refine mul_le_mul_of_nonneg_right ?_ (bump_nonneg p _)
  unfold extend
  split
  · exact c
  split
  · exact b s ⟨(lt_of_not_ge ‹¬s ≤ 0›).le,‹s ≤ T›⟩
  rw [norm_zero]
  exact (norm_nonneg _).trans c

theorem smooth_meas (a : Confined T F) (c : Continuous X) (k : ℝ) :
    Measurable (fun z : ℝ × Y => smooth T (X z.2) (fun s => F s z.2) k z.1) := by
  have m : Measurable (fun u : (ℝ × Y) × ℝ =>
      extend T (X u.1.2) (fun s => F s u.1.2) u.2 * atCenter k (u.1.1-k) u.2) :=
    (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (c.measurable.comp measurable_fst.snd) (Measurable.ite
      (measurableSet_le measurable_snd measurable_const)
      (a.meas.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const)).mul
      ((bump_smooth k).continuous.measurable.comp
        ((measurable_fst.fst.sub measurable_const).sub measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem patch (a : Confined T F) (k : IsCompact S) :
    IntegrableOn (Function.uncurry F) (Ioc 0 T ×ˢ S) := by
  obtain ⟨M,_,b⟩ := a.bound k
  refine (IntegrableOn.of_bound (isCompact_Icc.prod k).measure_lt_top
    a.meas.aestronglyMeasurable M ?_).mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod k.measurableSet)] with z hz
  exact b _ hz.1 _ hz.2

theorem temporal (a : Confined T F) (y : Y) :
    IntegrableOn (fun s => F s y) (Ioc 0 T) := by
  obtain ⟨M,_,b⟩ := a.bound (isCompact_singleton (x:=y))
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (a.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact b _ (Ioc_subset_Icc_self ht) _ rfl

theorem patch_recovery (a : Confined T F) (c : Continuous X) (k : IsCompact S)
    (p : ∀ n, 0 < κ n) (lim : Tendsto κ atTop (𝓝 0))
    (e : ∀ n, ∀ t ∈ Ioc 0 T, ∀ y ∈ S, U n t y = smooth T (X y) (fun s => F s y) (κ n) t) :
    Recovers T S U F := by
  let G (n : ℕ) (t : ℝ) (y : Y) := smooth T (X y) (fun s => F s y) (κ n) t
  obtain ⟨M,_,b⟩ := a.bound k
  obtain ⟨N,d⟩ := k.exists_bound_of_continuousOn c.continuousOn
  have bound (n : ℕ) (t : ℝ) (y : Y) (hy : y ∈ S) : ‖G n t y‖ ≤ max M N :=
    smooth_bound (p n) t (fun s hs => le_max_of_le_left (b s hs y hy))
      (le_max_of_le_right (d _ hy))
  have j (n : ℕ) : IntegrableOn (Function.uncurry (G n)) (Ioc 0 T ×ˢ S) := by
    refine (IntegrableOn.of_bound (isCompact_Icc.prod k).measure_lt_top
      (smooth_meas a c (κ n)).aestronglyMeasurable (max M N) ?_).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod k.measurableSet)] with z hz
    exact bound n _ _ hz.2
  have g (n : ℕ) : EqOn (Function.uncurry (U n)) (Function.uncurry (G n)) (Ioc 0 T ×ˢ S) :=
    fun z hz => e n z.1 hz.1 z.2 hz.2
  have ms := (measurableSet_Ioc (a:=(0:ℝ)) (b:=T)).prod k.measurableSet
  refine ⟨fun n => (j n).congr_fun (g n).symm ms,patch a k,?_⟩
  let A (n : ℕ) (y : Y) := ∫ t in Ioc 0 T, ‖G n t y - F t y‖
  have u : Tendsto κ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall p⟩
  have conv : Tendsto (fun n => ∫ y in S, A n y) atTop (𝓝 (∫ _y in S, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (max M N + M) * volume.real (Ioc 0 T)) ?_
      (integrableOn_const k.measure_lt_top.ne) ?_
      (ae_of_all _ fun y => (recover (temporal a y) (X y)).comp u)
    · exact fun n => ((smooth_meas a c (κ n)).sub a.meas).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    intro n
    filter_upwards [ae_restrict_mem k.measurableSet] with y hy
    refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun t ht => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (bound n t y hy) (b _ (Ioc_subset_Icc_self ht) _ hy))
  rw [integral_zero] at conv
  refine conv.congr (fun n => ?_)
  have ij := ((j n).sub (patch a k)).norm
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at ij
  have eq := integral_prod_symm _ ij
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at eq
  refine eq.symm.trans ?_
  exact setIntegral_congr_fun ms fun z hz => by
    change ‖G n z.1 z.2 - F z.1 z.2‖ = _
    rw [e n _ hz.1 _ hz.2]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
