/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinInvariant

/-! # Accounting for one index in the segment list -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

def available (Z Y : Type) (n : ℕ) : Set (Trail Z Y) := {h | n < length h}

def count (Z Y : Type) (n : ℕ) : Set (Trial Z Y) := {p | n = length p.1}

def slot (n : ℕ) (P : Measure (Trail Z Y)) :=
  (P.restrict (available Z Y n)).map (fun h => entry h n)

def increment (n : ℕ) (Q : Measure (Trial Z Y)) :=
  (Q.restrict (count Z Y n)).map (fun p => p.2.1)

theorem available_meas (n : ℕ) : MeasurableSet (available Z Y n) :=
  measurableSet_lt measurable_const length_meas

theorem count_meas (n : ℕ) : MeasurableSet (count Z Y n) :=
  measurableSet_eq_fun measurable_const (length_meas.comp measurable_fst)

instance finite_slot [IsFiniteMeasure P] (n : ℕ) : IsFiniteMeasure (slot n P) := by
  unfold slot
  infer_instance

theorem slot_add (n : ℕ) (P Q : Measure (Trail Z Y)) :
    slot n (P+Q) = slot n P + slot n Q := by
  rw [slot,Measure.restrict_add,Measure.map_add _ _ (entry_meas n)]
  rfl

theorem slot_seed (n : ℕ) (y₀ : Y) (α : Measure Z) : slot n (α.map (seed y₀)) = 0 := by
  have k : seed y₀ ⁻¹' available Z Y n = ∅ := by
    ext z
    simp [seed,available,length]
  rw [slot,Measure.restrict_map (seed_meas _) (available_meas n),k,
    Measure.restrict_empty,Measure.map_zero,Measure.map_zero]

theorem slot_extend (n : ℕ) (m : Measurable e) (Q : Measure (Trial Z Y)) :
    slot n (Q.map (extend e)) = slot n Q.fst + increment n Q := by
  let U : Set (Trial Z Y) := Prod.fst ⁻¹' available Z Y n
  have a : MeasurableSet U := (available_meas n).preimage measurable_fst
  have b := count_meas (Z:=Z) (Y:=Y) n
  have k : extend e ⁻¹' available Z Y n = U ∪ count Z Y n := by
    ext p
    exact Nat.lt_succ_iff.trans le_iff_lt_or_eq
  have d : Disjoint U (count Z Y n) :=
    disjoint_left.mpr fun _ h r => (show n < _ from h).ne r
  rw [slot,Measure.restrict_map (extend_meas m) (available_meas n),k,
    Measure.restrict_union d b,Measure.map_add _ _ (extend_meas m),Measure.map_add _ _ (entry_meas n)]
  congr 1
  · rw [slot,Measure.fst,Measure.restrict_map measurable_fst (available_meas n),
      Measure.map_map (entry_meas n) measurable_fst,Measure.map_map (entry_meas n) (extend_meas m)]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem a] with p hp
    exact entry_old _ _ hp
  · rw [Measure.map_map (entry_meas n) (extend_meas m)]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem b] with p hp
    rw [show n = length p.1 from hp]
    exact entry_new _ _

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
