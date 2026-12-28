/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCartesian

/-! # Bounds for finite sums of signed joint phase integrals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T : ℝ} {K : Set Space} {P : Fin 6 → Domain → ℝ} {H : ℝ → ℝ}

/-- The time measure in the dynamics is open on the left. The cone uses
the equivalent closed interval. -/
theorem time_region (T : ℝ) (K : Set Space) :
    region T K = (volume.restrict (Icc 0 T)).prod ((volume.restrict K).prod volume) := by
  rw [region,Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem region_time (T : ℝ) (K : Set Space) : ∀ᵐ z ∂region T K, z.1 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

theorem row_bound (i : ∀ i, Integrable (P i) (region T K))
    (u : IntegrableOn H (Icc 0 T))
    (b : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∀ i, Integrable (fun y : Point => P i (t,y)) ((volume.restrict K).prod volume)) →
      (∫ x in K, ∑ j, ∫ p, P j (t,x,p)) ≤ H t) :
    (∑ j, iterated T K (P j)) ≤ ∫ t in Icc 0 T, H t := by
  have i' (j : Fin 6) : Integrable (P j)
      ((volume.restrict (Icc 0 T)).prod ((volume.restrict K).prod volume)) := by
    rw [← time_region]
    exact i j
  have g (j : Fin 6) : IntegrableOn
      (fun t => ∫ y : Point, P j (t,y) ∂(volume.restrict K).prod volume) (Icc 0 T) :=
    (i' j).integral_prod_left
  have e (j : Fin 6) : iterated T K (P j) =
      ∫ t in Icc 0 T, ∫ y : Point, P j (t,y) ∂(volume.restrict K).prod volume := by
    rw [iterated_eq (i j),time_region,integral_prod _ (i' j)]
  simp_rw [e]
  rw [← integral_finsetSum _ (fun j _ => g j)]
  refine integral_mono_ae (integrable_finsetSum _ (fun j _ => g j)) u ?_
  have v := ae_all_iff.mpr fun j => (i' j).prod_right_ae
  filter_upwards [b,v] with t h k
  have m (j : Fin 6) : (∫ y : Point, P j (t,y) ∂(volume.restrict K).prod volume) =
      ∫ x in K, ∫ p, P j (t,x,p) := integral_prod _ (k j)
  simp_rw [m]
  rw [← integral_finsetSum _ (fun j _ => (k j).integral_prod_left)]
  exact h k

theorem row_fibers {t : ℝ}
    (g : ∀ i, Integrable (fun y : Point => P i (t,y)) ((volume.restrict K).prod volume)) :
    ∀ᵐ x ∂volume.restrict K, ∀ i, Integrable (fun p => P i (t,x,p)) :=
  ae_all_iff.mpr fun j => (g j).prod_right_ae

theorem rows_integrable {t : ℝ}
    (g : ∀ i, Integrable (fun y : Point => P i (t,y)) ((volume.restrict K).prod volume)) :
    IntegrableOn (fun x => ∑ j, ∫ p, P j (t,x,p)) K :=
  integrable_finsetSum _ fun j _ => (g j).integral_prod_left

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
