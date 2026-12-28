/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemove
public import PlasmaLean.Design.CircularMovingGraphConeGradientLaw

/-! # Momentum discrepancies on the physical wedge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

/-- The bounds need only hold on the open-left pulse interval. -/
structure Discrepancy (T L C : ℝ) (m : Fin 6 → Domain → ℝ) : Prop where
  size : 0 ≤ C
  meas : ∀ i, Measurable (m i)
  bound : ∀ i z, z.1 ∈ Ioc 0 T → m i z ∈ Icc 0 C
  support : ∀ i z, z.1 ∈ Ioc 0 T → m i z ≠ 0 → |z.2.1 2| < z.1 ∧ ‖z.2.2‖ ≤ L

/-- A common envelope independent of the dyadic scale. The value of the
majorant at zero is immaterial. -/
structure Weight (ν : Fin 6 → Domain → ℝ) : Prop where
  meas : ∀ i, Measurable (ν i)
  nonneg : ∀ i z, 0 ≤ ν i z
  major : ∀ i z, z.2.2 ≠ 0 → ν i z ≤ 2*(1+invSquare z.2.2)

def one : Fin 6 → Domain → ℝ := fun _ _ => 1

def singular (α : Fin 6 → ℝ) : Fin 6 → Domain → ℝ :=
  fun i z => if 0 < α i then invSquare z.2.2 else 0

theorem inv_pos (p : Space) : 0 ≤ invSquare p := by unfold invSquare; positivity

theorem one_weight : Weight one :=
  ⟨fun _ => measurable_const,fun _ _ => zero_le_one,
    fun _ z _ => by unfold one; linarith [inv_pos z.2.2]⟩

theorem singular_weight (α : Fin 6 → ℝ) : Weight (singular α) := by
  constructor
  · intro i
    unfold singular
    by_cases n : 0 < α i
    · simp only [n,ite_true]
      exact invSquare_measurable.comp proj.continuous.measurable
    · simp only [n,ite_false]
      exact measurable_const
  · intro i z
    unfold singular
    split
    · exact inv_pos _
    · exact le_rfl
  · intro i z _
    unfold singular
    split <;> linarith [inv_pos z.2.2]

def phase (T : ℝ) (m : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain) :=
  if z.1 ∈ Ioc 0 T then m i z else 0

def weighted (T : ℝ) (m ν : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain) :=
  ν i z * phase T m i z

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

theorem phase_eq (m : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain)
    (u : z.1 ∈ Ioc 0 T) : phase T m i z = m i z := by simp [phase,u]

namespace Discrepancy
variable (w : Discrepancy T L C m)
include w

theorem measurable_phase (i : Fin 6) : Measurable (phase T m i) :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_fst) (w.meas i) measurable_const

theorem box (i : Fin 6) (z : Domain) : phase T m i z ∈ Icc 0 C := by
  unfold phase
  split
  · exact w.bound i z (by assumption)
  · exact ⟨le_rfl,w.size⟩

theorem occupied {i : Fin 6} {z : Domain} (v : phase T m i z ≠ 0) :
    z.1 ∈ Ioc 0 T ∧ |z.2.1 2| < z.1 ∧ ‖z.2.2‖ ≤ L := by
  unfold phase at v
  split at v
  · exact ⟨by assumption,w.support i z (by assumption) v⟩
  · exact False.elim (v rfl)

theorem measurable (h : Weight ν) (i : Fin 6) : Measurable (weighted T m ν i) :=
  (h.meas i).mul (w.measurable_phase i)

theorem nonneg (h : Weight ν) (i : Fin 6) (z : Domain) : 0 ≤ weighted T m ν i z :=
  mul_nonneg (h.nonneg i z) (w.box i z).1

theorem wedge_zero (ν : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain)
    (u : z.1 ≤ |z.2.1 2|) : weighted T m ν i z = 0 := by
  exact mul_eq_zero_of_right _ (by_contra fun h => (w.occupied h).2.1.not_ge u)

theorem outside (ν : Fin 6 → Domain → ℝ) (i : Fin 6) (z : Domain)
    (u : L < ‖z.2.2‖) : weighted T m ν i z = 0 := by
  exact mul_eq_zero_of_right _ (by_contra fun h => u.not_ge (w.occupied h).2.2)

theorem inside {K : Set Space} (i : Fin 6) (u : L < R) : Inside T K R (m i) := by
  have j : ∀ᵐ z ∂region T K, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [j] with z p v
  exact ⟨(w.support i z p v).1,(w.support i z p v).2.trans_lt u⟩

end Discrepancy

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
