/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformPrice

/-! # Domination by the planar replacement cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Real Spatial
variable (c : Coordinates) {T L C B : ℝ} {X : Set Space} {f g : Domain → ℝ}

theorem test_exists (T L : ℝ) (k : IsCompact X) (s : ContDiff ℝ 2 g) :
    ∃ χ : Weight, (∀ i, ContDiff ℝ 2 (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      ∀ i t, t ∈ Icc 0 T → ∀ x ∈ X, ∀ p ∈ closedBall (0:Space) L,
        χ i (t,x,p) = g ((t,c.axial x),p) := by
  obtain ⟨ζ,d,h,e⟩ := Coordinates.plateau
    ((isCompact_Icc (a:=0) (b:=T)).prod (k.prod (isCompact_closedBall (0:Space) L)))
  let q := fun y : ℝ × Point => ((y.1,c.axial y.2.1),y.2.2)
  have u : ContDiff ℝ 2 q := by unfold q Coordinates.axial; fun_prop
  exact ⟨fun _ => ζ * (g ∘ q),fun _ => (d.of_le (by simp)).mul (s.comp u),
    fun _ => h.mul_right,fun _ t ht x hx p hp =>
      by simp [q,(e (t,x,p) ⟨ht,hx,hp⟩).eq_of_nhds]⟩

theorem scalar {u v r C a b : ℝ} (h : |u-v| ≤ C) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |(|u-r| *a)*b - (|u-v|)| ≤ |v-r| + C*(1-b*a) := by
  have l := mul_nonneg hb.1 ha.1
  have z := (mul_le_of_le_one_left ha.1 hb.2).trans ha.2
  have e := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr z)
  have m := mul_le_of_le_one_left (abs_nonneg (v-r)) z
  have s := mul_le_mul_of_nonneg_left (abs_sub_le u v r) l
  have k := mul_le_mul_of_nonneg_left (abs_sub_le u r v) l
  rw [abs_sub_comm r v] at k
  rw [abs_le]
  constructor <;> linarith only [e,m,s,k,mul_nonneg (abs_nonneg (u-v)) (sub_nonneg.mpr z)]

def diff (f : Domain → ℝ) (Y : Spacetime → Space → ℝ) (z : XP) :=
  Y z.1 z.2 - f ((z.1.fst,c.axial z.1.snd),z.2)

theorem compare_charge {χ : Weight} {Y : Spacetime → Space → ℝ}
    (i : Fin 6) (n : ℕ) (pl : 0 ≤ L)
    (a : Measurable f) (s : ContDiff ℝ 2 g) (kg : HasCompactSupport g)
    (h : ∀ x, |f x| ≤ B) (m : Measurable (Function.uncurry Y))
    (z : Base) (b : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      |diff c f Y (stamp z,p)| ≤ C)
    (eq : ∀ p ∈ closedBall (0:Space) L, χ i (z.2,z.1,p) = g ((z.2,c.axial z.1),p)) :
    |marginal χ (band n L) (delay n) Y i z - cost L (diff c f Y) z| ≤
      charge L C n f g (z.2,c.axial z.1) := by
  obtain ⟨J,j⟩ := kg.exists_bound_of_continuous s.continuous
  have k := (charge_regular (C:=C) (L:=L) n a s.continuous.measurable h j).2.1 (z.2,c.axial z.1)
  let u := fun p : Space => |Y (stamp z) p - g ((z.2,c.axial z.1),p)| * band n L p * delay n z.2
  let v := fun p : Space => |diff c f Y (stamp z,p)|
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have my : Measurable (Y (stamp z)) := m.comp (measurable_const.prodMk measurable_id)
  have iv : IntegrableOn v (closedBall 0 L) :=
    Integrable.of_bound (my.sub (a.comp
      ((measurable_const (a:=(z.2,c.axial z.1))).prodMk measurable_id))).norm.aestronglyMeasurable C
      (b.mono fun p hp => (Real.norm_of_nonneg (abs_nonneg _)).trans_le hp)
  have bd : ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      ‖u p - v p‖ ≤ price L C n f g ((z.2,c.axial z.1),p) := by
    filter_upwards [b] with p hp
    exact scalar (r:=g ((z.2,c.axial z.1),p)) hp (band_bound n L p)
      ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have mu : Measurable u := ((my.sub (s.continuous.measurable.comp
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
