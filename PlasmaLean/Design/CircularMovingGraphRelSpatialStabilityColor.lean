/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMesh

/-! # Choosing one subset that works at every time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
open Bath.Burn.Retain
namespace Balancing


variable {ι κ : Type} {S : Finset ι} {K : Finset κ} {M ε p A : ℝ}

/-- The choice is simultaneous for all signals and time endpoints.
The functions can vary in time at a rate independent of cell size. -/
theorem color (pM : 0 ≤ M) (e : 0 < ε) (q : p ∈ Icc (0:ℝ) 1)
    (K : Finset κ) (A : ℝ) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ {S : Finset ι} {f : ι → κ → ℝ → ℝ},
      (S.card:ℝ)*r^3 ≤ A →
      (∀ i ∈ S, ∀ j ∈ K, ∀ t ∈ Retain.I, |f i j t| ≤ M*r^3) →
      (∀ i ∈ S, ∀ j ∈ K, ∀ t ∈ Retain.I, ∀ u ∈ Retain.I, |f i j t - f i j u| ≤ M*|t-u|) →
      ∃ T ⊆ S, ∀ j ∈ K, ∀ t ∈ Retain.I,
        |(∑ i ∈ T, f i j t) - p*(∑ i ∈ S, f i j t)| ≤ ε := by
  obtain ⟨r,h,b⟩ := choose_mesh (A:=A) K.card pM e
  refine ⟨r,h,?_⟩
  intro S f a k l
  have w := b _ a
  let g : ι → κ × ℕ → ℝ := fun i j => f i j.1 (tick r j.2)
  obtain ⟨T,s,j⟩ := rounded (a:=g) (K:=K ×ˢ ticks r) (S:=S) (b:=M*r^3) q
    (fun i hi j hj => k i hi _ (Finset.mem_product.mp hj).1 _ (tick_mem h.1 (Finset.mem_product.mp hj).2))
    (half_pos e) (by rw [Finset.card_product,Nat.cast_mul]; exact w.1)
  refine ⟨T,s,?_⟩
  intro m hm t ht
  obtain ⟨n,hn,ne⟩ := tick_near h.1 ht
  have v (U : Finset ι) (u : U ⊆ S) :
      |(∑ i ∈ U, f i m t) - ∑ i ∈ U, f i m (tick r n)| ≤ S.card*M*r^4 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have w := Finset.sum_le_sum (s:=U) (fun i hi =>
      (l i (u hi) _ hm _ ht _ (tick_mem h.1 hn)).trans (mul_le_mul_of_nonneg_left ne pM))
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at w
    exact w.trans (by gcongr)
  have z := j (m,n) (Finset.mem_product.mpr ⟨hm,hn⟩)
  change |(∑ i ∈ T, f i m (tick r n)) - p*(∑ i ∈ S, f i m (tick r n))| ≤ ε/2 at z
  have d := mul_le_mul_of_nonneg_left (v S (Subset.refl _)) q.1
  have d' := d.trans (mul_le_of_le_one_left (by positivity) q.2)
  rw [← abs_of_nonneg q.1,← abs_mul] at d'
  have v' := v T s
  rw [abs_le] at v' z d' ⊢
  constructor <;> linarith only [v',z,d',w.2]

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
