/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoLimit

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

def box (T : ℝ) (K : Set Y) := (volume.restrict (Ioc 0 T)).prod (volume.restrict K)

theorem box_mem (T : ℝ) (k : IsCompact K) :
    ∀ᵐ z ∂box T K, z.1 ∈ Icc 0 T ∧ z.2 ∈ K := by
  unfold box
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)] with z a b
  exact ⟨Ioc_subset_Icc_self a,b⟩

theorem finite (T : ℝ) (k : IsCompact K) : IsFiniteMeasure (box T K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  unfold box
  infer_instance

theorem box_int {F : ℝ → Y → ℝ} (k : IsCompact K) (a : Confined T F) :
    Integrable (Function.uncurry F) (box T K) := by
  have := finite T k
  obtain ⟨B,_,b⟩ := a.bound k
  exact Integrable.of_bound a.meas.aestronglyMeasurable B
    ((box_mem T k).mono fun z m => b _ m.1 _ m.2)

theorem box_eq {F : ℝ → Y → ℝ} (k : IsCompact K) (a : Confined T F) :
    (∫ z, F z.1 z.2 ∂box T K) = ∫ t in Ioc 0 T, ∫ x in K, F t x :=
  integral_prod _ (box_int k a)

theorem box_off {F : ℝ → Y → ℝ} (k : IsCompact K) (a : Confined T F)
    (off : ∀ t x, x ∉ K → F t x = 0) :
    (∫ z, F z.1 z.2 ∂box T K) = ∫ t in Ioc 0 T, ∫ x, F t x := by
  rw [box_eq k a]
  simp_rw [setIntegral_eq_integral_of_forall_compl_eq_zero (off _)]

def lhsRaw (χ W U : ℝ → Y → ℝ) (V : ℝ → Y → Y) (t : ℝ) (x : Y) :=
  |U t x-W t x| * (-(dt χ t x + acting χ V t x))

theorem path_lhs (b : ScalePath) (i : Fin 6) (c : Probe T K χ)
    (w : ContDiff ℝ 1 (Function.uncurry W)) :
    Tendsto (fun j => ∫ t in Ioc 0 T, ∫ x,
      lhs j.1 χ W (averaged r i (b.a j.2*b.δ j.2) (b.δ j.2)) (speciesFlow r i) t x)
      stages (𝓝 (∫ t in Ioc 0 T, ∫ x, lhsRaw χ W (speciesPhase r i) (speciesFlow r i) t x)) := by
  have k := c.compact
  have := finite T k
  have f := confined_phase r i
  have v := confined_flow r i
  have a := confined w.continuous (T:=T)
  have g := ((confined (dt_cont c.smooth)).add (action v c.smooth)).through continuous_neg
  obtain ⟨B,_,m⟩ := g.bound k
  have u := fun j => confined_average r i (mul_pos (b.window j).1 (b.positive j)) (b.positive j)
  have it := fun j => ((u j).sub f).through continuous_abs
  have h0 := b.phase r i k (n:=1) (Or.inl rfl)
  simp only [pow_one] at h0
  have h := product_limit (μ:=box T K)
    (F:=fun j => Function.uncurry (averaged r i (b.a j*b.δ j) (b.δ j)))
    (G:=Function.uncurry (speciesPhase r i)) (H:=Function.uncurry W)
    (W:=fun z => -(dt χ z.1 z.2 + acting χ (speciesFlow r i) z.1 z.2))
    (B:=B) ((box_mem T k).mono fun z l => by rw [← Real.norm_eq_abs]; exact m _ l.1 _ l.2)
    (box_int k (((f.sub a).through continuous_abs).mul g))
    (fun j => box_int k (it j))
    (fun R p j => box_int k ((((u j).sub a).through (phi_one p).continuous).mul g))
    (h0.congr fun j => (box_eq k (it j)).symm)
  rw [← box_off (F:=lhsRaw χ W (speciesPhase r i) (speciesFlow r i)) k
    (((f.sub a).through continuous_abs).mul g) (fun t x l => by
      simp [lhsRaw,acting,(c.zero t x l).1,(c.zero t x l).2])]
  apply h.congr'
  filter_upwards [stage_left.eventually (eventually_gt_atTop 0)] with j hj
  rw [← box_off k (cl v w hj (u j.2) c) (fun t x l => by
      simp [lhs,acting,(c.zero t x l).1,(c.zero t x l).2])]
  simp only [lhs,Function.uncurry,mul_neg]

theorem path_initial (b : ScalePath) (i : Fin 6) (c : Probe T K χ)
    (w : ContDiff ℝ 1 (Function.uncurry W)) (l r₀ : Seed (charges e)) (Z : ℝ) :
    Tendsto (fun j => ∫ x, χ 0 x * phi j.1
      (averagedStart l r₀ Z i (b.a j.2*b.δ j.2) (b.δ j.2) x-W 0 x))
      stages (𝓝 (∫ x, χ 0 x * |seedProfile l r₀ Z i x-W 0 x|)) := by
  have k := c.compact
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  have m := (slice_space c.smooth 0).continuous
  have q := (slice_space w 0).continuous
  obtain ⟨B,h⟩ := k.exists_bound_of_continuousOn m.continuousOn
  have it : IntegrableOn (seedProfile l r₀ Z i) K :=
    (seedProfile_local l r₀ Z i).integrableOn_isCompact k
  have a := fun j => initial_smooth l r₀ Z i (mul_pos (b.window j).1 (b.positive j)) (b.positive j)
  have t := b.initial l r₀ Z i k (n:=1) (Or.inl rfl)
  simp only [pow_one] at t
  have p := product_limit (μ:=volume.restrict K) (F:=fun j => averagedStart l r₀ Z i (b.a j*b.δ j) (b.δ j))
    (G:=seedProfile l r₀ Z i) (H:=W 0) (W:=χ 0) (B:=B)
    ((ae_restrict_mem k.measurableSet).mono fun x hx => by rw [← Real.norm_eq_abs]; exact h x hx)
    (((it.sub (q.continuousOn.integrableOn_compact k)).abs).mul_bdd m.aestronglyMeasurable ((ae_restrict_mem k.measurableSet).mono h))
    (fun j => (((a j).continuousOn.integrableOn_compact k).sub it).abs)
    (fun R p j => (((phi_one p).continuous.comp ((a j).sub q)).mul m).continuousOn.integrableOn_compact k) t
  have z (G : Y → ℝ) : (∫ x in K, G x * χ 0 x) = ∫ x, χ 0 x * G x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [c.off 0 x hx])]
    simp_rw [mul_comm (χ 0 _)]
  simp_rw [z] at p
  exact p

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
