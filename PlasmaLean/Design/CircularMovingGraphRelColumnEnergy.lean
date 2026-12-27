/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnBounds
public import PlasmaLean.Design.CircularMovingGraphRelCapLocalObserve
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMatch

/-! # Uniform energy of the projected Maxwell source and observed fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W h A L S : ℝ}
    {F : ℝ → Total → Total} {p : 0 ≤ T} {k : MaxwellGroup.Kernel}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

theorem projected_energy (unit : k.UnitAt h) {J : Current} (pa : 0 ≤ A)
    (b : ∀ᵐ x, ‖J x‖ ≤ A) :
    ‖k.source (project k axis W J)‖ ≤ Real.sqrt (volume.real (ball (0:Space) (W+1))) * A := by
  let g := project k axis W J
  have l : ∀ᵐ x, ‖g x‖ ≤ A := projected_bound unit pa b
  have z : ∀ᵐ x, x ∉ closedBall (0:Space) W → g x = 0 := by
    filter_upwards [project_ae k axis W J] with x hx off
    exact hx.trans (indicator_of_notMem off _)
  have i : MemLp ((closedBall (0:Space) W).indicator fun _ => A) 2 volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) W)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (memLp_const _)
  have j : MemLp (⇑g) 2 volume := by
    apply i.mono' (Lp.stronglyMeasurable g).aestronglyMeasurable
    filter_upwards [l,z] with x a e
    by_cases d : x ∈ closedBall (0:Space) W
    · rwa [indicator_of_mem d]
    simp [e d,d]
  let V := j.toLp _
  have eq : ⇑g =ᵐ[volume] V := j.coeFn_toLp.symm
  have loc : localization 0 (W+1) V = V := by
    apply Lp.ext
    filter_upwards [localized 0 (W+1) V,eq,z] with x d a c
    change localize _ _ V x = _
    rw [d]
    by_cases m : x ∈ ball (0:Space) (W+1)
    · rw [indicator_of_mem m]
    rw [indicator_of_notMem m,← a,c (fun hx => m (closedBall_subset_ball (lt_add_one _) hx))]
  rw [k.source_eq_blend eq]
  refine (k.blend_le V unit).trans ?_
  rw [← loc]
  apply CapLocal.local_cap 0 le_rfl pa
  filter_upwards [eq,l] with x d a
  rwa [← d]

def stateCeiling (q : Fin 6 → ℝ) (T W A L U : ℝ) :=
  U + T * (Real.sqrt (volume.real (ball (0:Space) (W+1))) * CapLocal.ceiling q A L)

variable (r : Model m q pm k p noField axis W ρ M N P R F x₀ u₀ u f)
    (unit : k.UnitAt h) (stop : S ≤ T) (pos : 0 ≤ A)
    (cap : ∀ t ∈ Icc 0 S, M+t*N ≤ A)
    (off : ∀ t ∈ Icc 0 S, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0)

include r unit stop pos cap off in
theorem Model.state_bound {t : ℝ} (ht : t ∈ Icc 0 S) :
    ‖u (projIcc 0 T p t)‖ ≤ stateCeiling q T W A L ‖u₀‖ := by
  have it : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans stop⟩
  rw [projIcc_of_mem p it,r.driven]
  refine (MaxwellGroup.estimate u₀ r.drive_cont ht.1).trans (add_le_add le_rfl ?_)
  let C := Real.sqrt (volume.real (ball (0:Space) (W+1))) * CapLocal.ceiling q A L
  have cp := CapLocal.ceiling_pos q pos L
  have cn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) cp
  calc
    _ ≤ ∫ _ in (0:ℝ)..t, C := by
      apply intervalIntegral.integral_mono_on ht.1 (r.drive_cont.norm.intervalIntegrable ..)
        intervalIntegrable_const
      intro s hs
      have a : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
      have b := CapLocal.bounded_moments m q pm
        ((r.box s ⟨hs.1,a.2.trans stop⟩).mono (cap s a)) (off _ a)
      rw [Model.drive,norm_neg]
      exact projected_energy unit cp (b.mono fun _ h => h.2)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right it.2 cn

theorem observe_energy (unit : k.UnitAt h) (U : MaxwellGroup.State)
    (a : Space) (d : ℝ) :
    (∫ x in ball a d, ‖k.observe U x‖^2) ≤ ‖U‖^2 := by
  have j : (∫ x in ball a d, ‖k.observe U x‖^2) = ‖localization a d (k.blend U)‖^2 := by
    rw [local_norm,ballEnergy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (k.blend_observe U)] with x h
    rw [h]
  rw [j]
  exact pow_le_pow_left₀ (norm_nonneg _) ((localization_bound _ _ _).trans (k.blend_le U unit)) _

include r unit stop pos cap off in
theorem Model.energy_bounds {t : ℝ} (ht : t ∈ Icc 0 S) (a : Space) (d : ℝ) :
    (∫ x in ball a d, ‖(E k p u).val t x‖^2) ≤ (stateCeiling q T W A L ‖u₀‖)^2 ∧
    (∫ x in ball a d, ‖(B k p noField u).val t x‖^2) ≤
      ‖readB‖^2 * (stateCeiling q T W A L ‖u₀‖)^2 := by
  let U := u (projIcc 0 T p t)
  have b := (observe_energy unit U a d).trans (pow_le_pow_left₀ (norm_nonneg _)
    (r.state_bound unit stop pos cap off ht) 2)
  have i : IntegrableOn (fun x => ‖k.observe U x‖^2) (ball a d) :=
    (((k.observe_smooth U).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a d)).mono_set ball_subset_closedBall
  constructor
  · exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i
      (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (readE_bound (k.observe U x)) 2)).trans b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (i.const_mul _)
  filter_upwards with x
  change ‖readB (k.observe U x) + (0:Space)‖^2 ≤ ‖readB‖^2 * ‖k.observe U x‖^2
  rw [add_zero,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (readB.le_opNorm _) _

def fieldCeiling (q : Fin 6 → ℝ) (T W A L U : ℝ) :=
  (1+‖readB‖^2) * (stateCeiling q T W A L U)^2

theorem fieldCeiling_nonneg (q : Fin 6 → ℝ) (T W A L U : ℝ) :
    0 ≤ fieldCeiling q T W A L U := by unfold fieldCeiling; positivity

include r unit stop pos cap off in
theorem Model.field_bound {t : ℝ} (ht : t ∈ Icc 0 S) (a : Space) (d : ℝ) :
    (∫ x in ball a d, ‖(E k p u).val t x‖^2) +
    (∫ x in ball a d, ‖(B k p noField u).val t x‖^2) ≤
      fieldCeiling q T W A L ‖u₀‖ := by
  obtain ⟨l,b⟩ := r.energy_bounds unit stop pos cap off ht a d
  rw [fieldCeiling,add_mul,one_mul]
  exact add_le_add l b

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
