/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarProjection

/-! # Offset moment of ballistic launch packets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {f : Space → ℝ}

def prior (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (y : RayPoint) :=
  Translate.seedProfile l r₀ Z i (offset (Front.velocity i y.2) y.1,y.2)

theorem prior_meas (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) :
    Measurable (prior l r₀ Z i) := by
  have u : Continuous (fun y : RayPoint => Front.velocity i y.2) :=
    (speed_smooth i).continuous.comp continuous_snd
  have v : Continuous (fun y : RayPoint => offset (Front.velocity i y.2) y.1) :=
    continuous_fst.snd.sub (u.mul continuous_fst.fst)
  exact (Translate.seedProfile_meas l r₀ Z i).comp (v.prodMk continuous_snd).measurable

theorem prior_int (l r₀ : Seed (charges e)) (Z : ℝ) (ph : 0 < h) (c : Continuous f)
    (T R : ℝ) (i : Fin 6) :
    Integrable (transported h i f (prior l r₀ Z i)) (Front.region T R) := by
  obtain ⟨A,a,b⟩ := Translate.seedProfile_uniform l r₀
  exact transported_int ph c (prior_meas l r₀ Z i)
    (fun _ => Translate.seedProfile_bound a b Z i _) T R i

theorem packet (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (x : ℝ) :
    (fun p => lineLaunch l r₀ Z x (i,p)) =ᵐ[volume]
      (fun p => Translate.seedProfile l r₀ Z i (x,p)) := by
  have z : ∀ᵐ p : Space, (0:Cell) (i,p) = 0 :=
    species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i
  filter_upwards [species_ae (seedCell_ae l) i,species_ae (seedCell_ae r₀) i,z] with p a b c
  simp only [lineLaunch,Translate.seedProfile]
  split
  · split <;> assumption
  exact c

def entry (l r₀ : Seed (charges e)) (Z : ℝ) (i : Fin 6) (f : Space → ℝ) (h : ℝ)
    (x : Change.Y) :=
  test h (0,x.1) * (x.1 * f x.2 * Translate.seedProfile l r₀ Z i x)

theorem entry_int (l r₀ : Seed (charges e)) (Z h : ℝ) (i : Fin 6) (c : Continuous f) (R : ℝ) :
    Integrable (entry l r₀ Z i f h) ((volume : Measure ℝ).prod (volume.restrict (ball 0 R))) := by
  let K := Icc (-Z) Z ×ˢ closedBall (0:Space) R
  have k : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have m := (Translate.seedProfile_local l r₀ Z i).integrableOn_isCompact k
  have d : Continuous (fun y : Change.Y => test h (0,y.1) * (y.1 * f y.2)) :=
    ((smooth h).continuous.comp (continuous_const.prodMk continuous_fst)).mul
      (continuous_fst.mul (c.comp continuous_snd))
  have j : IntegrableOn (entry l r₀ Z i f h) K := by
    have e := m.mul_continuousOn d.continuousOn k
    refine e.congr_fun ?_ k.measurableSet
    intro x _
    simp only [entry]
    ring
  rw [← Measure.restrict_univ (μ:=(volume : Measure ℝ)),Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  apply (j.integrable_indicator k.measurableSet).restrict.congr
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_ball)] with y hy
  rw [indicator_apply_eq_self]
  intro n
  have a : ¬ |y.1| ≤ Z := fun w => n ⟨abs_le.mp w,ball_subset_closedBall hy.2⟩
  simp [entry,Translate.seedProfile,a]

/-- Pairing with the initial slot is exactly transport along the
straight free rays, with the same finite normal launch interval. -/
theorem prior_eq (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) (c : Continuous f)
    (ph : 0 < h) (small : 4*h ≤ T) (cap : L < R) (Z : ℝ) :
    (∫ y, transported h i f (prior l r₀ Z i) y ∂Front.region T R) =
    ∫ x : ℝ, integralTest (place i f) (lineLaunch l r₀ Z x) * xTest h (0,x) := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  have j := prior_int l r₀ Z ph c T R i
  have k := entry_int l r₀ Z h i c R
  rw [Front.region,integral_prod_symm _ j]
  trans ∫ y, entry l r₀ Z i f h y ∂(volume : Measure ℝ).prod (volume.restrict (ball 0 R))
  · rw [integral_prod_symm _ k]
    apply integral_congr_ae
    unfold Front.region at j
    filter_upwards [j.prod_left_ae] with p hp
    exact pull ph small (Front.velocity i p)
      (fun x => x * f p * Translate.seedProfile l r₀ Z i (x,p)) hp
  rw [integral_prod _ k]
  apply integral_congr_ae
  filter_upwards with x
  rw [test_place,integral_congr_ae ((packet l r₀ Z i x).mono
    (fun p hp => congrArg (· * f p) hp))]
  have cut : (∫ p in ball (0:Space) R, Translate.seedProfile l r₀ Z i (x,p) * f p) =
      ∫ p, Translate.seedProfile l r₀ Z i (x,p) * f p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p n
    have hp := cap.trans_le (not_lt.mp (mt mem_ball_zero_iff.mpr n))
    simp [Translate.seedProfile,a.cap i _ hp,b.cap i _ hp]
  rw [← cut,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with p
  simp only [entry,xTest]
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
