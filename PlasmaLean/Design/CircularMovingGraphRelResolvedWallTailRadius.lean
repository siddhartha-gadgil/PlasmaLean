/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailSource
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitSpectra

/-! # Explicit momentum radii for newly created thermal particles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier

open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

/-- Entry radii in keV/c, ordered as deuterium, tritium, electrons, ash. -/
def radius : Fin 4 → ℝ := ![27400,33600,190,27400]

theorem radius_pos (i : Fin 4) : 0 < radius i := by
  fin_cases i <;> norm_num [radius]

theorem cutoff {m k r : ℝ} {p : Space} (hm : 0 < m) (hk : 0 ≤ k)
    (b : 0 ≤ r) (e : k*(2*m+k) ≤ r^2) (h : r < ‖p‖) : k ≤ shellK m p := by
  by_contra! j
  have w := (sq_lt_sq₀ b (norm_nonneg _)).mpr h
  rw [shell_id (m:=m)] at w
  have g := shellK_nonneg m p
  exact w.not_ge ((mul_le_mul j.le (by linarith : 2*m + shellK m p ≤ 2*m+k)
    (by linarith) hk).trans e)

theorem thermal_slot (i : Fin 4) :
    i.castSucc.castSucc ≠ 4 ∧ i.castSucc.castSucc ≠ 5 := by
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem outside_radius {a : Preparation} (f : a.Sharp) (i : Fin 4) {p : Space}
    (v : radius i < ‖p‖) : outside a.p (i.castSucc.castSucc,p) := by
  fin_cases i
  · simp [outside,Local.Reaction.place,Fin.ext_iff]
  · simp [outside,Local.Reaction.place,Fin.ext_iff]
  · change 190 < ‖p‖ at v
    have e := cutoff (m:=restEnergy Bosch.electron) (k:=34)
      (by linarith only [mass_bounds.1]) (by norm_num)
      (by norm_num) (by linarith only [mass_bounds.2.1]) v
    exact ⟨rfl,f.1.cutoff p (by linarith only [e]),f.2.cutoff p e⟩
  · change 27400 < ‖p‖ at v
    have e := cutoff (m:=restEnergy Bosch.A) (k:=100)
      (by norm_num [restEnergy,Bosch.A]) (by norm_num)
      (by norm_num) (by norm_num [restEnergy,Bosch.A]) v
    exact ⟨a.p.ash.window.cutoff p e,rfl,rfl⟩

/-- The positive part is supported by the preparation spectra even in a
disturbed cell. Negative terms can have arbitrary support. -/
theorem production_support {a : Preparation} (f : a.Sharp)
    {P₀ : Parameters} {C L : ℝ} {u : Cell} (h : Packed P₀ C L u) (i : Fin 4) :
    ∀ᵐ p, radius i < ‖p‖ → rawLaw a.p P₀ u (i.castSucc.castSucc,p) ≤ 0 := by
  filter_upwards [species_ae (source_le a.p h) i.castSucc.castSucc] with p e
  exact fun v => e (thermal_slot i).1 (thermal_slot i).2 (outside_radius f i v)

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
