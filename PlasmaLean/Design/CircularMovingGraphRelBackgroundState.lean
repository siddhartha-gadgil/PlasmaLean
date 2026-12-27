/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesHistory
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothSolenoidal
public import PlasmaLean.Design.CircularCartesianTotal

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff

variable {H : Space → Space} (h : MemLp H 2 volume) (k : Kernel)

def coilState : State := magnetic.compLp (h.toLp H)

theorem coil_ae : ∀ᵐ x, coilState h x = magnetic (H x) := by
  filter_upwards [magnetic.coeFn_compLp (h.toLp H),h.coeFn_toLp] with x a b
  rw [coilState,a,b]

theorem coil_real : RealState (coilState h) := by
  filter_upwards [coil_ae h] with x a i
  rw [a]
  fin_cases i <;> simp [magnetic]

theorem read_magnetic (x : Space) : readB (magnetic x) = x := by
  ext i
  fin_cases i <;> simp [readB,magnetic]

theorem read_electric (x : Space) : readE (magnetic x) = 0 := by
  ext i
  fin_cases i <;> simp [readE,magnetic]

def incident : Bath.Burn.Rel.Flight.Field :=
  sample k (le_refl 0) readB (ContinuousMap.const _ (coilState h))

theorem incident_eq (t : ℝ) (x : Space) :
    (incident h k).val t x = readB (k.observe (coilState h) x) := rfl

theorem incident_smooth (t : ℝ) : ContDiff ℝ ∞ ((incident h k).val t) :=
  readB.contDiff.comp (k.observe_smooth _)

theorem incident_convolution (t : ℝ) (x : Space) :
    (incident h k).val t x = ∫ y, k.f (x-y) • H y := by
  rw [incident_eq,Kernel.observe,← readB.integral_comp_comm (k.observe_int _ _)]
  apply integral_congr_ae
  filter_upwards [coil_ae h] with y e
  rw [e,map_smul,read_magnetic]

theorem no_electric (x : Space) : readE (k.observe (coilState h) x) = 0 := by
  rw [Kernel.observe,← readE.integral_comp_comm (k.observe_int _ _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coil_ae h] with y e
  rw [e,map_smul,read_electric,smul_zero];rfl

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
