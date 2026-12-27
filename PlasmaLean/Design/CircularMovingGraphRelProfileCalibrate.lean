/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelProfileLaw

/-! # Radial calibration of electron and helium profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ContDiff

namespace Profile

def pressure {m cap : ℝ} (p : Profile m cap) := p.mean (pressureAt m)
def energy {m cap : ℝ} (p : Profile m cap) := p.mean id
def velocity {m cap : ℝ} (p : Profile m cap) := p.mean (velocityAt m)

theorem pressure_cont {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) :
    ContinuousAt (pressureAt m) k := by
  unfold pressureAt
  fun_prop (disch := positivity)

theorem low {m : ℝ} (h : 510 < m) :
    ∃ p : Profile m 24, p.pressure = 13 := by
  have hm : 0 < m := by linarith
  apply calibrate hm (r := 0) (s := 20) (F := pressureAt m)
    (by norm_num) (by norm_num) (by norm_num [pressureAt]) _
    (fun _ hk => pressure_cont hm hk)
  rw [pressureAt,lt_div_iff₀ (by positivity)]
  linarith

theorem high {m : ℝ} (h : 510 < m) :
    ∃ p : Profile m 55, p.pressure = 31 := by
  have hm : 0 < m := by linarith
  apply calibrate hm (r := 0) (s := 40) (F := pressureAt m)
    (by norm_num) (by norm_num) (by norm_num [pressureAt]) _
    (fun _ hk => pressure_cont hm hk)
  rw [pressureAt,lt_div_iff₀ (by positivity)]
  linarith

theorem slow {m : ℝ} (hm : 0 < m) :
    ∃ p : Profile m 100, p.energy = 22.5 :=
  calibrate hm (r := 0) (s := 40) (F := id) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ => continuousAt_id)

end Profile

/-- One choice of three densities retained for every control value. -/
structure Calibrated where
  low : Profile (restEnergy Bosch.electron) 24
  high : Profile (restEnergy Bosch.electron) 55
  ash : Profile (restEnergy Bosch.A) 100
  lo : low.pressure = 13
  hi : high.pressure = 31
  slow : ash.energy = 22.5

theorem calibrated : Nonempty Calibrated := by
  obtain ⟨l,u⟩ := Profile.low mass_bounds.1
  obtain ⟨h,v⟩ := Profile.high mass_bounds.1
  obtain ⟨a,b⟩ := Profile.slow (show 0 < restEnergy Bosch.A by linarith [mass_bounds.2.2.2.2])
  exact ⟨⟨l,h,a,u,v,b⟩⟩

namespace Calibrated
variable (p : Calibrated)

theorem electrons :
    KineticProfile (restEnergy Bosch.electron) 24 13 p.low.energy ∧
    KineticProfile (restEnergy Bosch.electron) 55 31 p.high.energy ∧
    Observation 510 24 13 p.low.velocity ∧ Observation 510 55 31 p.high.velocity := by
  have h := mass_bounds.1
  have m : 0 < restEnergy Bosch.electron := by linarith
  rw [← p.lo,← p.hi]
  exact ⟨p.low.kinetic m,p.high.kinetic m,p.low.observation (by norm_num) h.le,
    p.high.observation (by norm_num) h.le⟩

theorem helium :
    KineticProfile (restEnergy Bosch.A) 100 p.ash.pressure 22.5 ∧
    Observation 1875000 100 p.ash.pressure p.ash.velocity ∧
    p.ash.pressure ∈ Icc 0 22.5 := by
  have h := mass_bounds.2.2.2.2
  have m : 0 < restEnergy Bosch.A := by linarith
  have k := p.ash.kinetic m
  have o := p.ash.observation (by norm_num : (0:ℝ) < 1875000) h.le
  rw [← p.slow]
  exact ⟨k,o,o.nonneg.trans o.upper,k.below⟩

theorem slope : (p.high.energy-p.low.energy)/18 ∈ Ioo (1:ℝ) 1.09 :=
  electron_slope p.electrons.1 p.electrons.2.1
end Calibrated

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
