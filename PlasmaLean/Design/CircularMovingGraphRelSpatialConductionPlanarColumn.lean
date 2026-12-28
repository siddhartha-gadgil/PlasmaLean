/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarError

/-! # Comparison of the nonlinear column with the launch impulse -/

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

open Rel.Kernel.Local.Reaction Column
variable {u v : Seed (charges e)} {M P D Z : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ}

/-- Free streams entering the fan from opposite sides. -/
def ballistic (u v : Seed (charges e)) := stream u true + stream v false

theorem ballistic_box (u v : Seed (charges e)) : ∃ A, PhaseBox A (ballistic u v) := by
  obtain ⟨b,h⟩ := stream_box u true
  obtain ⟨c,k⟩ := stream_box v false
  refine ⟨b+c,fun i => ⟨(h i).1.add (k i).1,?_⟩⟩
  intro z p
  exact ⟨add_nonneg ((h i).2 z p).1 ((k i).2 z p).1,
    add_le_add ((h i).2 z p).2 ((k i).2 z p).2⟩

private theorem point_in {a b : ℝ} {p : ℝ → Prop} (lt : a < b) (h : ∀ᵐ x, p x) :
    ∃ x ∈ Ioo a b, p x := by
  by_contra! n
  have z := measure_mono_null (show Ioo a b ⊆ {x | ¬ p x} from n) (ae_iff.mp h)
  rw [Real.volume_Ioo] at z
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne' z

theorem covers (hz : 0 < Z) (h : ∀ᵐ x, Kinetic.Supported L (lineLaunch u v Z x)) :
    Kinetic.Supported L (seedCell u) ∧ Kinetic.Supported L (seedCell v) := by
  obtain ⟨x,⟨l,r⟩,a⟩ := point_in (neg_lt_zero.mpr hz) h
  obtain ⟨y,⟨i,j⟩,b⟩ := point_in hz h
  rw [lineLaunch,ite_eq_left (abs_le.mpr ⟨l.le,r.le.trans hz.le⟩),ite_eq_left r] at a
  rw [lineLaunch,ite_eq_left (abs_le.mpr ⟨(neg_nonpos.mpr hz.le).trans i.le,j.le⟩),
    ite_eq_right (not_lt.mpr i.le)] at b
  exact ⟨a,b⟩

def seedImpulse (u : Seed (charges e)) (left : Bool) (X Y : Space) (t : ℝ) :=
  ∑ i : Fin 6, (charges e i)^2 *
    ∫ p, u.val (i,p) * (∫ s in (0:ℝ)..t, beam (masses i) left X Y s p)

theorem seed_eq {a : Rel.Kernel.Preparation} {c N : ℝ} (z : Rel.Kernel.Zone a c N)
    (n : 0 ≤ N) (e : ℝ) (left : Bool) (X Y : Space) (t : ℝ) :
    seedImpulse (initialSeed z e N n) left X Y t = impulse z e left X Y t := rfl

theorem seed_force (h : Kinetic.Supported L (seedCell u)) (ht : 0 ≤ t)
    (left : Bool) (X Y : Space) :
    freeTotal e L t X Y (stream u left) = seedImpulse u left X Y t := by
  apply Finset.sum_congr rfl
  intro i _
  rw [stream_integral u left i ht]
  congr 1
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [species_ae h i,species_ae (seedCell_ae u) i] with p hp he out
  have z : u.val (i,p) = 0 := he.symm.trans (hp out)
  rw [z,zero_mul]

theorem free_add (u v : Seed (charges e)) (X Y : Space) (L t : ℝ) :
    freeTotal e L t X Y (ballistic u v) =
      freeTotal e L t X Y (stream u true) + freeTotal e L t X Y (stream v false) := by
  obtain ⟨b,h⟩ := stream_box u true
  obtain ⟨c,k⟩ := stream_box v false
  unfold freeTotal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have eq : freeTerm (masses i) X Y (ballistic u v i) =
      freeTerm (masses i) X Y (stream u true i) + freeTerm (masses i) X Y (stream v false i) := by
    funext z
    simp [freeTerm,ballistic,add_mul]
  rw [eq,integral_add' (free_int h i (masses_pos i) X Y t L)
    (free_int k i (masses_pos i) X Y t L),mul_add]

/-- Self-consistent planar Lorentz part of the transverse current
against the actual phase density. Only the explicit L¹ discrepancy can
contribute at quadratic order. The field feedback itself is cubic. -/
theorem column_error (r : Realization T e M P D Z L d par angle W u v)
    (s : ∀ y, W y = if y < 0 then X else Y) (hz : 0 < Z) (ht : 0 ≤ t) :
    let g := linePhase r.b r.g
    |forceTotal e L t W g - (seedImpulse u true X Y t + seedImpulse v false X Y t)| ≤
      price r.C e L t X Y g (ballistic u v) := by
  obtain ⟨a,b⟩ := covers hz r.solution.bounds.launch
  obtain ⟨A,f⟩ := ballistic_box u v
  rw [← seed_force a ht,← seed_force b ht,← free_add]
  exact total_error r.solution.bounds.phase f e L ht s

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
