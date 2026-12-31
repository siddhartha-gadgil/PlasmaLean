/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipSlots

/-! # Uniform momentum gradients on compactly supported reference cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Momentum
open Isotropic
variable {ι E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G]

open Rel.Kernel.Local Rel.Transfer Isotropic
open Rel.Kernel.Local.Reaction (Parameters species_ae)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Pulse.Exterior
variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : ι → Fin 6 → Space → ℝ} {V : ι → ℝ → Cell}
    (r : ∀ i, Track b s P Q (u i) (V i))
    (seed : ∀ j : Fin 6, FamilyBound (fun i (_ : ℝ) => u i j))

theorem Tracked.values {a : Preparation} {L : ℝ}
    {Y : ι → Pulse.Exterior.Profile} (g : ∀ i, ReferenceCell a s P 10 L (Y i) (V i))
    {j : Fin 6} (tr : Tracked V j) :
    FamilyBound (fun i t p => Y i j (t,p)) := by
  obtain ⟨F,f,o⟩ := tr
  intro R
  obtain ⟨C,p,m⟩ := f R
  refine ⟨C,p,?_⟩
  intro i t ht
  have c : Continuous (fun x => Y i j (t,x)) :=
    ((g i).smooth j).continuous.comp (continuous_const.prodMk continuous_id)
  have e : F i t = fun x => Y i j (t,x) :=
    Measure.eq_of_ae_eq (((o i).ae t ht).symm.trans (species_ae ((g i).agrees _ ht) j))
      ((o i).cts _) c
  have w := m i t ht
  rw [e] at w
  exact w

include r seed in
theorem gradients {a : Preparation} {L : ℝ}
    {Y : ι → Pulse.Exterior.Profile} (g : ∀ i, ReferenceCell a s P 10 L (Y i) (V i))
    (w : Windows s)
    (cap : ∀ i j t, t ∈ Icc (0:ℝ) 10 → ∀ p : Space, Q < ‖p‖ → Y i j (t,p) = 0) :
    ∃ B ≥ (0:ℝ), ∀ i j t, t ∈ Icc (0:ℝ) 10 → ∀ p : Space,
      ‖fderiv ℝ (fun x => Y i j (t,x)) p‖ ≤ B := by
  choose C c b using fun j => (six r seed w j).values g (Q+1)
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => c j,?_⟩
  intro i j t ht p
  refine le_trans ?_ (Finset.single_le_sum (f:=C) (fun j _ => c j) (Finset.mem_univ j))
  apply norm_fderiv_le_of_lip' ℝ (c j)
  by_cases m : ‖p‖ ≤ Q
  · have e : ‖p‖ < Q+1 := m.trans_lt (lt_add_one _)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds e)] with y h
    exact (b j i t ht y h.le).2 p e.le
  have e := not_le.mp m
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds e)] with y h
  rw [cap i j t ht _ h,cap i j t ht _ e,sub_zero,norm_zero]
  exact mul_nonneg (c j) (norm_nonneg _)

end Momentum

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
