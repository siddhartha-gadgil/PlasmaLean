/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarCubic

/-! # Free-streaming profiles on the forward fan -/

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
variable {m t T C e L : ℝ} {J : ℝ × ℝ → Space} {X Y : Space} {W : ℝ → Space}

variable {q : Fin 6 → ℝ} (u : Seed q) (left : Bool)

/-- The launch density transported freely from one half-line, with a
harmless zero convention on the edges of the open fan. -/
def stream (u : Seed q) (left : Bool) : Densities := fun i z p =>
  (window left z.1 (V (masses i) p 2)).indicator (fun _ => u.val (i,p)) z.2

theorem stream_box : ∃ A, PhaseBox A (stream u left) := by
  obtain ⟨A,a⟩ := u.compact.exists_bound_of_continuous u.cont
  have cap (x) : u.val x ≤ A := (le_abs_self _).trans (a x)
  have pos : 0 ≤ A := (u.nonneg 0).trans (cap 0)
  refine ⟨A,fun i => ⟨?_,?_⟩⟩
  · have c := (V_smooth (masses_pos i)).continuous
    have m : MeasurableSet {z : RayPoint | z.1.2 ∈ window left z.1.1 (V (masses i) z.2 2)} := by
      cases left <;> refine (measurableSet_lt ?_ ?_).inter (measurableSet_lt ?_ ?_) <;>
        exact Continuous.measurable (by fun_prop)
    exact Measurable.ite m
      (u.cont.measurable.comp (measurable_const.prodMk measurable_snd)) measurable_const
  intro z p
  unfold stream
  by_cases h : z.2 ∈ window left z.1 (V (masses i) p 2)
  · rw [indicator_of_mem h]
    exact ⟨u.nonneg _,cap _⟩
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,pos⟩

private theorem cross_section (i : Fin 6) (ht : 0 ≤ t) (p X Y : Space) :
    (∫ x in Ioo (-t) t, freeTerm (masses i) X Y (stream u left i) ((t,x),p)) =
    u.val (i,p) * beam (masses i) left X Y t p := by
  let w := window left t (V (masses i) p 2)
  let a := response (masses i) (fanE X Y) (fanB X Y) p
  have wm : MeasurableSet w := by cases left <;> simp [w,window,measurableSet_Ioo]
  obtain ⟨sub,h⟩ := window_in (masses_pos i) ht left p
  have e : (fun x => freeTerm (masses i) X Y (stream u left i) ((t,x),p)) =
      w.indicator (fun _ => u.val (i,p) * a) := by
    funext x
    change w.indicator (fun _ => u.val (i,p)) x * a = _
    by_cases m : x ∈ w
    · rw [indicator_of_mem m,indicator_of_mem m]
    rw [indicator_of_notMem m,indicator_of_notMem m,zero_mul]
  rw [e,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ n => indicator_of_notMem (mt (@sub _) n) _),integral_indicator_const _ wm,
    beam_eq (masses_pos i) ht left]
  change volume.real (window left t (V (masses i) p 2)) * (u.val (i,p) * a) = _
  rw [h]
  unfold kernel a
  ring

/-- Fubini in the physical phase measure. The beam integral and the
space-time force term against free transport agree on each momentum cap. -/
theorem stream_integral (i : Fin 6) (ht : 0 ≤ t) (X Y : Space) (L : ℝ) :
    (∫ z in fanRegion t L, freeTerm (masses i) X Y (stream u left i) z) =
    ∫ p in closedBall (0:Space) L,
      u.val (i,p) * (∫ s in (0:ℝ)..t, beam (masses i) left X Y s p) := by
  obtain ⟨A,b⟩ := stream_box u left
  have h := free_int b i (masses_pos i) X Y t L
  let R := {z : ℝ × ℝ | z.1 ∈ Ioc 0 t ∧ -z.1 < z.2 ∧ z.2 < z.1}
  have mr : MeasurableSet R := (measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_lt measurable_fst.neg measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
  unfold IntegrableOn fanRegion at h
  unfold fanRegion
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at h ⊢
  rw [integral_prod_symm _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_left_ae] with p hp
  let f := fun z => freeTerm (masses i) X Y (stream u left i) (z,p)
  have k : Integrable (R.indicator f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff mr).mpr hp
  change (∫ z in R, f z) = _
  rw [← integral_indicator mr,Measure.volume_eq_prod,integral_prod _ k,
    intervalIntegral.integral_of_le ht,← integral_const_mul,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Ioc 0 t
  · rw [indicator_of_mem hs,← cross_section u left i hs.1.le p X Y,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with x
    simp only [R,f,indicator,mem_ofPred,hs,true_and,mem_Ioo]
  rw [indicator_of_notMem hs]
  simp only [R,indicator,mem_ofPred,hs,false_and,ite_false,integral_zero]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
