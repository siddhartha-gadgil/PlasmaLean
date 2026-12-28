/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTiling
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTraceBound

/-! # Families of uniformly splittable weak measurements -/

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


abbrev Reading := ℝ → Space → ℝ

structure Track (D : Set Space) (f : Reading) (M : ℝ) : Prop where
  pos : 0 ≤ M
  int : ∀ t ∈ Retain.I, IntegrableOn (f t) D
  size : ∀ r ∈ Ioc (0:ℝ) 1, ∀ i, ∀ t ∈ Retain.I, |mass (D ∩ box r i) f t| ≤ M*r^3
  time : ∀ r ∈ Ioc (0:ℝ) 1, ∀ i, ∀ t ∈ Retain.I, ∀ s ∈ Retain.I,
    |mass (D ∩ box r i) f t - mass (D ∩ box r i) f s| ≤ M*|t-s|

def LinearReading (W : Set Space) (f : Reading) :=
  ∀ {D : Set Space}, Regular D → D ⊆ W → ∃ M : ℝ, Track D f M

variable {f g : Reading} {W D Z : Set Space} {M N p r : ℝ}

theorem Track.mono (h : Track D f M) (e : M ≤ N) : Track D f N :=
  ⟨h.pos.trans e,h.int,fun r hr i t ht => (h.size r hr i t ht).trans
    (mul_le_mul_of_nonneg_right e (pow_nonneg hr.1.le 3)),
    fun r hr i t ht s hs => (h.time r hr i t ht s hs).trans
      (mul_le_mul_of_nonneg_right e (abs_nonneg _))⟩

theorem box_mass (D : Set Space) (h : r ∈ Ioc (0:ℝ) 1) (i : Index) :
    volume.real (D ∩ box r i) ≤ r^3 :=
  (measureReal_mono inter_subset_right (box_regular h i).1.bd.measure_lt_top.ne).trans_eq
    (box_volume h.1 i)

theorem constant : LinearReading W (fun _ _ => 1) := by
  intro D d _
  refine ⟨1,zero_le_one,fun _ _ => integrableOn_const d.bd.measure_lt_top.ne,?_,?_⟩
  · intro r h i t _
    rw [mass,setIntegral_const,smul_eq_mul,mul_one,one_mul,abs_of_nonneg measureReal_nonneg]
    exact box_mass _ h i
  intro r h i t _ s _
  simp [mass]

theorem linear_of_weak (a : Cube.Weak W f) : LinearReading W f := by
  intro D d sub
  obtain ⟨M,S,J,b⟩ := a
  obtain ⟨C,k⟩ := tube_of_regular d
  let B := max M (M*(4*(C+108)) + M)
  have p : M ≤ B := le_max_left ..
  have v (t) (ht : t ∈ Retain.I) := (b.density t ht).2.filter_mono
    (ae_mono (Measure.restrict_mono sub le_rfl))
  refine ⟨B,b.pos.trans p,fun t ht => IntegrableOn.of_bound d.bd.measure_lt_top
    (b.density t ht).1.aestronglyMeasurable M (v t ht),?_,?_⟩
  · intro r h i t ht
    have fd : volume (D ∩ box r i) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_left d.bd.measure_lt_top.ne
    have y := norm_integral_le_of_norm_le (integrableOn_const (C:=M) fd)
      ((v t ht).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))
    rw [Real.norm_eq_abs,setIntegral_const,smul_eq_mul,mul_comm] at y
    exact y.trans (mul_le_mul p (box_mass _ h i) measureReal_nonneg (b.pos.trans p))
  intro r h i t ht s hs
  obtain ⟨o,a⟩ := box_regular h i
  refine (measured_bound (k.inter a) (d.inter o) (inter_subset_left.trans sub) b _ ht _ hs).trans
    (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hh := (box_mass D h i).trans (pow_le_one₀ h.1.le h.2)
  exact le_max_of_le_right (add_le_add le_rfl (mul_le_of_le_one_left b.pos hh))

theorem LinearReading.mask (a : LinearReading W f) (m : Regular Z) :
    LinearReading W (fun t => Z.indicator (f t)) := by
  intro D d sub
  obtain ⟨M,h⟩ := a (d.inter m) (inter_subset_left.trans sub)
  have e (r i t) : mass (D ∩ box r i) (fun t => Z.indicator (f t)) t =
      mass ((D ∩ Z) ∩ box r i) f t := by
    rw [mass,setIntegral_indicator m.op.measurableSet,mass,inter_right_comm]
  refine ⟨M,h.pos,?_,fun r hr i t ht => by rw [e]; exact h.size r hr i t ht,?_⟩
  · intro t ht
    rw [IntegrableOn,integrable_indicator_iff m.op.measurableSet,
      IntegrableOn,Measure.restrict_restrict m.op.measurableSet,inter_comm]
    exact h.int t ht
  intro r hr i t ht s hs
  rw [e,e]
  exact h.time _ hr _ _ ht _ hs

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
