/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarKato

/-! # Cancellation of the exact launch pairing -/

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

def gap (l r₀ : Seed (charges e)) (i : Fin 6) (p : Space) :=
  |l.val (i,p) - r₀.val (i,p)|

def weightedGap (l r₀ : Seed (charges e)) (i : Fin 6) (h : ℝ) (y : RayPoint) :=
  weight h (Front.velocity i y.2) y.1 * gap l r₀ i y.2

theorem gap_zero (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) {p : Space}
    (hp : L < ‖p‖) : gap l r₀ i p = 0 := by
  simp [gap,a.cap i p hp,b.cap i p hp]

theorem gap_int (l r₀ : Seed (charges e)) (ph : 0 < h) (T R : ℝ) (i : Fin 6) :
    Integrable (weightedGap l r₀ i h) (Front.region T R) := by
  obtain ⟨A,u⟩ := l.compact.exists_bound_of_continuous l.cont
  obtain ⟨B,v⟩ := r₀.compact.exists_bound_of_continuous r₀.cont
  have c : Continuous (fun y : RayPoint => gap l r₀ i y.2) :=
    ((l.cont.sub r₀.cont).abs).comp (continuous_const.prodMk continuous_snd)
  apply (weight_phase ph T R i).mul_bdd c.aestronglyMeasurable (c:=A+B)
  filter_upwards with y
  rw [Real.norm_eq_abs,gap,abs_abs,← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (u _) (v _))

theorem trace_int (l r₀ u : Seed (charges e)) (i : Fin 6) (Z : ℝ)
    (ph : 0 < h) (pu : 0 < U) :
    Integrable (traceCost l r₀ u i Z h U) := by
  have ct := (smooth h).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  obtain ⟨S,k⟩ := cropped_probe (T:=0) (by positivity : 0 < 4*h) pu ct
    (contDiff_const (c:=(1:ℝ))) (nonneg h) (fun _ => zero_le_one) (fun _ _ _ => rfl)
  have m := (Translate.seedProfile_local l r₀ Z i).integrableOn_isCompact k.compact
  have d : Continuous (fun y : Change.Y => u.val (i,y.2)) :=
    u.cont.comp (continuous_const.prodMk continuous_snd)
  rw [← integrableOn_iff_integrable_of_support_subset (s:=S) (by
    intro x hx; exact by_contra fun n => hx (by simp [traceCost,k.off _ x n]))]
  have y := (slice_space k.smooth 0).continuous
  obtain ⟨C,bc⟩ := k.compact.exists_bound_of_continuousOn y.continuousOn
  exact (m.sub (d.continuousOn.integrableOn_compact k.compact)).abs.bdd_mul
    y.aestronglyMeasurable ((ae_restrict_mem k.compact.measurableSet).mono bc)

theorem trace_sum (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) (ph : 0 < h)
    (pu : 0 < U) (reach : L < U) (locality : 4*h ≤ Z) (x : Change.Y) :
    traceCost l r₀ l i Z h U x + traceCost l r₀ r₀ i Z h U x =
      test h (0,x.1) * gap l r₀ i x.2 := by
  unfold traceCost Kato.tensor
  rw [cropped_eq (by positivity : 0 < 4*h) (off ph) (0,x.1)
    (show ((0:ℝ),x.1).1 ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)]
  by_cases hz : test h (0,x.1) = 0
  · simp [hz]
  have m := (support ph (show 0 ≤ ((0:ℝ),x.1).1 from le_rfl) hz).2.1.le.trans locality
  by_cases p : ‖x.2‖ ≤ U
  · have v : Kato.capped U (fun _ => 1) x.2 = 1 := by
      simp [Kato.capped,Radial.one pu (t:=‖x.2‖) (by rw [abs_norm]; exact p)]
    rw [v,mul_one,Translate.seedProfile,ite_eq_left m]
    split <;> simp [gap,abs_sub_comm]
  have q := reach.trans (lt_of_not_ge p)
  simp [Translate.seedProfile,a.cap i _ q,b.cap i _ q,gap]

/-- The launch term for the two radial comparisons is the initial
pairing of the freely transported gap. This exact identity removes an
error proportional to the width of the initial support of the test. -/
theorem trace_cancel (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) (ph : 0 < h)
    (pu : 0 < U) (reach : L < U) (wide : U ≤ R) (locality : 4*h ≤ Z) (small : 4*h ≤ T) :
    (∫ x, traceCost l r₀ l i Z h U x) + (∫ x, traceCost l r₀ r₀ i Z h U x) =
    ∫ y, weightedGap l r₀ i h y ∂Front.region T R := by
  have : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance
  rw [← integral_add (trace_int _ _ _ _ _ ph pu) (trace_int _ _ _ _ _ ph pu)]
  simp_rw [trace_sum a b i ph pu reach locality]
  rw [Front.region,Measure.volume_eq_prod,integral_prod_mul (fun x => test h (0,x)) (gap l r₀ i),
    integral_prod_symm _ (gap_int l r₀ ph T R i)]
  simp only [weightedGap,integral_mul_const,weight_mass ph small,integral_const_mul]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact gap_zero a b i ((reach.trans_le wide).trans_le (not_lt.mp (mt mem_ball_zero_iff.mpr hy)))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
