/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedJoint
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCost

/-! # The retarded bound on a spatial probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {m α : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}
    {t L : ℝ} {c : Retarded.Profile} {D : Set Space} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ}

def bill (α : Fin 6 → ℝ) (F Q : Slots ℝ) (G : Slots Space) (t L : ℝ)
    (x : Spacetime) := ∑ i, ∫ p in closedBall (0:Space) L, cost α F Q G t i (x,p)

/-- Local assumptions on ordinary and weighted moment integrals. -/
structure Budget (t L : ℝ) (D : Set Space) (α : Fin 6 → ℝ)
    (F Q : Slots ℝ) (G : Slots Space) (Y : Spacetime → ℝ) : Prop where
  phase : ∀ i, Integrable (F i) (sectionMeasure t D (closedBall 0 L))
  finite : ∀ i, Integrable (cost α F Q G t i) (sectionMeasure t D (closedBall 0 L))
  total : IntegrableOn Y (sectionSet t D)
  bound : ∀ᵐ x ∂volume.restrict (sectionSet t D), bill α F Q G t L x ≤ Y x

def ceiling (t : ℝ) (D : Set Space) (K : Space → ℝ) (Y : Spacetime → ℝ) :=
  ∫ w : Ray, (∫ y in sectionSet t D, Y y * K (back t w y)) ∂sphereLaw

theorem column_bound (a : Budget t L D α F Q G Y) (cp : IsCompact D)
    (ck : Continuous K) (pk : ∀ x, 0 ≤ K x) (w : Ray)
    (R : Slots ℝ) {A : ℝ} (pa : 0 ≤ A)
    (h : ∀ i, ∀ᵐ y ∂sectionMeasure t D (closedBall 0 L), |R i y| ≤ A * cost α F Q G t i y) :
    |∑ i, ∫ y, K (back t w y.1) * R i y ∂sectionMeasure t D (closedBall 0 L)| ≤
      A * ∫ y in sectionSet t D, Y y * K (back t w y) := by
  have l (i) := (a.finite i).integral_prod_left
  have u : Integrable (bill α F Q G t L) (volume.restrict (sectionSet t D)) :=
    integrable_finsetSum _ fun i _ => l i
  have j : Continuous (Function.uncurry (fun w : Ray => fun y : Spacetime => K (back t w y))) :=
    ck.comp (back_cont t)
  obtain ⟨S,k,s⟩ := Comparison.section_box t cp
  have loc : ∃ S, IsCompact S ∧ ∀ᵐ x ∂volume.restrict (sectionSet t D), x ∈ S := Exists.intro S (And.intro k
    ((ae_restrict_mem (section_meas t cp.measurableSet)).mono fun _ hy => s hy))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_mono_ae
    ((ray_int u j loc).2 w) ((ray_int a.total j loc).2 w)
    (a.bound.mono fun x hx => mul_le_mul_of_nonneg_right hx (pk _))) pa)
  unfold bill
  simp_rw [Finset.sum_mul]
  have d := fun i => (ray_int (l i) j loc).2 w
  rw [integral_finsetSum _ (fun i _ => d i),Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have jp : Continuous (Function.uncurry (fun w : Ray => fun y : XP => K (back t w y.1))) :=
    j.comp (show Continuous (fun y : Ray × XP => (y.1,y.2.1)) by fun_prop)
  have ip := (ray_int (a.finite i) jp (phase_box t L cp)).2 w
  have e := integral_prod _ ip
  simp only [integral_mul_const] at e
  erw [← e,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (ip.const_mul _) ?_
  filter_upwards [h i] with y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pk _)]
  exact (mul_le_mul_of_nonneg_left hy (pk _)).trans_eq (by ring)

/-- No derivative norm of the scalar probe occurs in the bound. -/
theorem flux_bound (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i))
    (sg : Sample.Singular L rate) (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {t : ℝ} {D : Set Space} {K : Space → ℝ}
      {F Q : Slots ℝ} {G : Slots Space} {Y : Spacetime → ℝ},
      IsCompact D → ContDiff ℝ 1 K → (∀ x, 0 ≤ K x) →
      Budget t L D α F Q G Y → Balance t L D m rate F Q G b K →
      |flux t L D F c b K| ≤ A * ceiling t D K Y := by
  obtain ⟨A,pa,est⟩ := residue_bound pm e cc sg off
  refine ⟨A,pa,?_⟩
  intro t D K F Q G Y cp ck pk a eq
  have j : Continuous (Function.uncurry (fun w : Ray => fun y : Spacetime => K (back t w y))) :=
    ck.continuous.comp (back_cont t)
  obtain ⟨S,k,s⟩ := Comparison.section_box t cp
  have loc : ∃ S, IsCompact S ∧ ∀ᵐ x ∂volume.restrict (sectionSet t D), x ∈ S :=
    ⟨S,k,(ae_restrict_mem (section_meas t cp.measurableSet)).mono fun _ hy => s hy⟩
  rw [flux_identity pm e cc ck cp a.phase eq,← Real.norm_eq_abs,ceiling,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((ray_int a.total j loc).1.integral_prod_left).const_mul A)
  filter_upwards with w
  rw [Real.norm_eq_abs]
  apply column_bound a cp ck.continuous pk w _ pa
  intro i
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (section_meas t cp.measurableSet)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae
      (show ∀ᵐ p : Space, p ≠ 0 by simp [ae_iff]))] with y h d u
  exact est F Q G t w i y h.1.2.le d u

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
