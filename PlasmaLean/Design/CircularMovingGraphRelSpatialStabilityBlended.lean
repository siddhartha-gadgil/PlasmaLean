/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDecompose

/-! # Algebra of time-weighted readouts for simultaneous splitting -/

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

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {f g : Reading} {W D Z : Set Space} {M N p r ε : ℝ} {K : Finset Reading}


theorem Blended.add (a : Blended W f) (b : Blended W g) :
    Blended W (fun t x => f t x + g t x) := by
  classical
  refine ⟨fun d s _ ht => (a.int d s _ ht).add (b.int d s _ ht),?_⟩
  intro ε h
  obtain ⟨K,u,r,pr,v⟩ := a.reduce _ (half_pos h)
  obtain ⟨L,w,s,ps,y⟩ := b.reduce _ (half_pos h)
  refine ⟨K ∪ L,fun f l => by rcases Finset.mem_union.mp l with h|h; exact u _ h; exact w _ h,min r s,lt_min pr ps,?_⟩
  intro D Z p d sub z sl j t ht
  have i := v d sub z sl (fun f k => (j f (Finset.mem_union_left _ k)).mono (min_le_left ..)) t ht
  have k := y d sub z sl (fun f k => (j f (Finset.mem_union_right _ k)).mono (min_le_right ..)) t ht
  unfold mass at i k ⊢
  have zz := sl.trans sub
  rw [integral_add (a.int z zz _ ht) (b.int z zz _ ht),
    integral_add (a.int d sub _ ht) (b.int d sub _ ht)]
  rw [abs_le] at i k ⊢
  constructor <;> linarith

theorem Blended.scale (a : Blended W f) {b : ℝ → ℝ} {M : ℝ}
    (h : ∀ t ∈ Retain.I, |b t| ≤ M) :
    Blended W (fun t x => b t * f t x) := by
  refine ⟨fun d s _ ht => (a.int d s _ ht).const_mul _,?_⟩
  intro ε e
  have m : 0 < |M|+1 := by positivity
  obtain ⟨K,k,r,pr,u⟩ := a.reduce _ (div_pos e m)
  refine ⟨K,k,r,pr,?_⟩
  intro D Z p d sub z sl g t ht
  have k := u d sub z sl g t ht
  unfold mass at k ⊢
  rw [integral_const_mul,integral_const_mul,mul_left_comm p,← mul_sub,abs_mul]
  have y : |b t| ≤ |M|+1 := (h t ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul y k (abs_nonneg _) m.le).trans_eq (mul_div_cancel₀ _ m.ne')

theorem Blended.sub (a : Blended W f) (b : Blended W g) :
    Blended W (fun t x => f t x - g t x) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using a.add
    (b.scale (b:=fun _ => -1) (M:=1) (by intro; simp))

theorem Blended.mask (a : Blended W f) (m : Regular Z) :
    Blended W (fun t => Z.indicator (f t)) := by
  classical
  refine ⟨?_,?_⟩
  · intro D d s t ht
    rw [IntegrableOn,integrable_indicator_iff m.op.measurableSet,
      IntegrableOn,Measure.restrict_restrict m.op.measurableSet,inter_comm]
    exact a.int (d.inter m) (inter_subset_left.trans s) _ ht
  intro ε e
  obtain ⟨K,k,r,pr,u⟩ := a.reduce _ e
  let l : Reading → Reading := fun g t => Z.indicator (g t)
  refine ⟨K.image l,?_,r,pr,?_⟩
  · intro g h
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp h
    exact LinearReading.mask (k y j) m
  intro D X p d s z sub h
  have w (A B : Set Space) (g : Reading) (t : ℝ) (m : MeasurableSet B) :
      mass A (fun s => B.indicator (g s)) t = mass (A ∩ B) g t := by
    rw [mass,mass,setIntegral_indicator m]
  intro t ht
  rw [w _ _ _ _ m.op.measurableSet,w _ _ _ _ m.op.measurableSet]
  refine u (d.inter m) (inter_subset_left.trans s) (z.inter m) (inter_subset_inter sub (Subset.refl Z))
    ?_ t ht
  intro g j s hs
  rw [← w _ _ _ _ m.op.measurableSet,← w _ _ _ _ m.op.measurableSet]
  exact h _ (Finset.mem_image_of_mem l j) _ hs

theorem Blended.sum {ι : Type} {K : Finset ι} {g : ι → Reading}
    (h : ∀ i ∈ K, Blended W (g i)) : Blended W (fun t x => ∑ i ∈ K, g i t x) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,zero_mul] using
      (LinearReading.blended (W:=W) constant).scale (b:=fun _ => 0) (M:=0) (by simp)
  | @insert i K j ih =>
    simp only [Finset.sum_insert j]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun _ h₁ => h _ (Finset.mem_insert_of_mem h₁))

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
