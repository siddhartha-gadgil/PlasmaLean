/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformCompare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformMarginal

/-! # Time and momentum cutoffs with no smoothing of the target -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real Spatial
variable (c : Coordinates) {T R L C B : ℝ} {X : Set Space} {f g : Domain → ℝ}

theorem exact_charge (T R L : ℝ) (p : 0 ≤ T) (a : Measurable f)
    (h : ∀ x, |f x| ≤ B) (pc : 0 ≤ C) {ε : ℝ} (pe : 0 < ε) :
    ∃ n : ℕ,
      IntegrableOn (charge L C n f f) (Icc 0 T ×ˢ Icc (-R) R) ∧
      (∀ x t, Integrable (plane (charge L C n f f) x t)) ∧
      flatCost T R (charge L C n f f) ≤ ε := by
  have cp : IsCompact (slabBall T R L) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have : IsFiniteMeasure (volume.restrict (slabBall T R L)) :=
    isFiniteMeasure_restrict.mpr cp.measure_lt_top.ne
  have i : IntegrableOn f (slabBall T R L) :=
    Integrable.of_bound a.aestronglyMeasurable B (ae_of_all _ h)
  let d := ε/(2*(2*π*T+1))
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨n,j⟩ := (((discarded T R L).const_mul C).eventually
    (gt_mem_nhds (show C*0 < d by simpa using pd))).exists
  obtain ⟨_,_,v⟩ := charge_regular (L:=L) (C:=C) n a a h h
  have o : IntegrableOn (discard n L) (slabBall T R L) :=
    Integrable.of_bound (discard_meas n L).aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_of_nonneg (discard_range n L x).1).trans_le (discard_range n L x).2)
  have y := (i.sub i).abs
  simp only [Pi.sub_apply] at y
  have z : IntegrableOn (price L C n f f) (slabBall T R L) := y.add (o.const_mul C)
  have eq : (∫ x in slabBall T R L, price L C n f f x) ≤ 2*d := by
    unfold price
    rw [integral_add y (o.const_mul C),integral_const_mul,two_mul]
    refine add_le_add ?_ j.le
    simpa using pd.le
  unfold IntegrableOn slabBall at z
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at z
  refine ⟨n,z.integral_prod_left,v,?_⟩
  have nn (x) : 0 ≤ charge L C n f f x := integral_nonneg fun _ =>
    add_nonneg (abs_nonneg _) (mul_nonneg pc (discard_range n L _).1)
  unfold flatCost
  simp_rw [abs_of_nonneg (nn _)]
  unfold charge
  rw [← integral_prod _ z,Measure.prod_restrict]
  have l : 2*(2*π*T+1)*d = ε := mul_div_cancel₀ _ (by positivity)
  exact (mul_le_mul_of_nonneg_left eq (by positivity : 0 ≤ 2*π*T)).trans (by nlinarith)

theorem compare_exact {χ : Weight} {Y : Spacetime → Space → ℝ}
    (i : Fin 6) (n : ℕ) (pl : 0 ≤ L)
    (a : Measurable f)
    (h : ∀ x, |f x| ≤ B) (m : Measurable (Function.uncurry Y))
    (z : Base) (b : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      |diff c f Y (stamp z,p)| ≤ C)
    (eq : ∀ p ∈ closedBall (0:Space) L, χ i (z.2,z.1,p) = f ((z.2,c.axial z.1),p)) :
    |marginal χ (band n L) (delay n) Y i z - cost L (diff c f Y) z| ≤
      charge L C n f f (z.2,c.axial z.1) := by
  have k := (charge_regular (C:=C) (L:=L) n a a h h).2.1 (z.2,c.axial z.1)
  let u := fun p : Space => |Y (stamp z) p - f ((z.2,c.axial z.1),p)| * band n L p * delay n z.2
  let v := fun p : Space => |diff c f Y (stamp z,p)|
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have my : Measurable (Y (stamp z)) := m.comp (measurable_const.prodMk measurable_id)
  have iv : IntegrableOn v (closedBall 0 L) :=
    Integrable.of_bound (my.sub (a.comp
      ((measurable_const (a:=(z.2,c.axial z.1))).prodMk measurable_id))).norm.aestronglyMeasurable C
      (b.mono fun p hp => (Real.norm_of_nonneg (abs_nonneg _)).trans_le hp)
  have bd : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      ‖u p - v p‖ ≤ price L C n f f ((z.2,c.axial z.1),p) := by
    filter_upwards [b] with p hp
    exact scalar (r:=f ((z.2,c.axial z.1),p)) hp (band_bound n L p)
      ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have mu : Measurable u := ((my.sub (a.comp
    (measurable_const.prodMk measurable_id))).norm.mul (band_smooth n L).continuous.measurable).mul
      measurable_const
  have iu : IntegrableOn u (closedBall 0 L) := by
    have mv : Measurable v := (my.sub (a.comp
      ((measurable_const (a:=(z.2,c.axial z.1))).prodMk measurable_id))).norm
    simpa [IntegrableOn] using (k.mono' (mu.sub mv).aestronglyMeasurable bd).add iv
  have e : marginal χ (band n L) (delay n) Y i z = ∫ p in closedBall 0 L, u p := by
    unfold marginal
    rw [← integral_mul_const,← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s:=closedBall (0:Space) L) (fun p hp => ?_)]
    · apply setIntegral_congr_fun measurableSet_closedBall
      exact fun p hp => by rw [eq p hp]
    have o : band n L p = 0 := by
      by_contra q
      exact hp (mem_closedBall_zero_iff.mpr (band_range n pl (subset_tsupport _ q)).2)
    rw [o,mul_zero,zero_mul]
  rw [e]
  change |(∫ p in closedBall 0 L, u p) - ∫ p in closedBall 0 L, v p| ≤ _
  rw [← integral_sub iu iv]
  exact norm_integral_le_of_norm_le k bd

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
