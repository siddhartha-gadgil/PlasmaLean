/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketLaws

/-! # Vanishing of each momentum distribution on the wedge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}
variable {f : Cone.Box} {A B S N t : ℝ}

theorem gap_ae (h : ∀ᵐ z : ℝ, ∀ᵐ x, f.val t z x = 0) :
    ∀ᵐ x : Space, gap f (t,x) = 0 := by
  rw [← cart_preserves.map_eq,cart_embedding.ae_map_iff]
  have u : Measurable (fun y => gap f (t,cart y)) :=
    (gap_meas f).comp (measurable_const.prodMk cart_preserves.measurable)
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun u measurable_const)).mpr ?_
  simpa only [cart,gap_stack] using h

theorem Discrepancy.fiber_vanish (w : Discrepancy T L C m)
    (ht : t ∈ Ioc 0 T) {x : Space} (h : gap (ordinary w) (t,x) = 0) (i : Fin 6) :
    ∀ᵐ p, m i (t,x,p) = 0 := by
  change (boxOf w one_weight).val t (x 2) (lateral x) = 0 at h
  rw [val_eq,density] at h
  have j := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    integral_nonneg (fun p => w.nonneg one_weight j (t,x,p)))).mp h i (Finset.mem_univ _)
  have y := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun p => w.nonneg one_weight i (t,x,p)) (w.fiber one_weight i t x)).mp j
  filter_upwards [y] with p hp
  change weighted T m one i (t,x,p) = 0 at hp
  rwa [weighted,phase_eq m i (t,x,p) ht,one,one_mul] at hp

/-- A vanishing integrated density forces the physical discrepancy of
each species to vanish on almost every fiber. -/
theorem vanish_of_inputs (w : Discrepancy T L C m) (v : Family r α R)
    (l : L < R) (o : 0 < B) (j : R ≤ B) (wf : f.Wedge T)
    (b : 0 ≤ S) (tr : Multiplier.Translations r α S)
    (p : 0 ≤ A) (plain : BaseInput r f m B A) (mixed : MixedInput v f m B A)
    (field : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x ≤ N * Cone.retarded (Cone.packet (ordinary w) f (activeSingular w α) t) t z x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ p, m i (t,x,p) = 0 := by
  have a : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc 0 T := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [a,spherical_of_inputs w v l o j wf b tr p plain mixed field] with t ht h
  have g := gap_ae (f := f) (t := t) (h.mono fun _ y => y.mono fun _ z => z.1)
  have k := gap_ae (f := ordinary w) (t := t) (h.mono fun _ y => y.mono fun _ z => z.2.1)
  filter_upwards [g,k] with x hx mx
  exact ⟨hx,w.fiber_vanish ht mx⟩

theorem vanish_region (w : Discrepancy T L C m) (K : Set Space)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ p, m i (t,x,p) = 0) :
    ∀ᵐ z ∂region T K, gap f (Remove.location z) = 0 ∧ ∀ i, m i z = 0 := by
  let E := fun z : Domain => gap f (Remove.location z) = 0 ∧ ∀ i, m i z = 0
  have y : MeasurableSet {z | E z} := by
    simp only [E,ofPred_and,ofPred_forall]
    exact (measurableSet_eq_fun
      ((gap_meas f).comp Remove.location.continuous.measurable) measurable_const).inter
      (MeasurableSet.iInter (fun i => measurableSet_eq_fun (w.meas i) measurable_const))
  rw [time_region]
  refine (Measure.ae_prod_iff_ae_ae y).mpr ?_
  filter_upwards [h] with t ht
  have k : MeasurableSet {a : Point | E (t,a)} :=
    y.preimage (measurable_const.prodMk measurable_id)
  refine (Measure.ae_prod_iff_ae_ae k).mpr ?_
  filter_upwards [ae_restrict_of_ae ht] with x hx
  filter_upwards [ae_all_iff.mpr hx.2] with p hp
  exact ⟨hx.1,hp⟩

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
