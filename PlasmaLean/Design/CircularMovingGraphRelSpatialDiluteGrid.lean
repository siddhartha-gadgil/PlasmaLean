/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCenter

/-! # Thermal energy in each cut measured on the enlarged grid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k : ℝ} {D : Set Space}

/-- The cubical grid is carried along with the rest of the device.
Each mean uses the whole enlarged cube, including for partial cuts. -/
def centered (k : ℝ) (f : Thermal) (g : Finset (Fin 3 → ℤ)) (D : Set Space) (t : ℝ) :=
  ∑ i ∈ g, ∑ j : Fin 4, ∫ x in D ∩ region k (unitCube i),
    centeredMoment ⟨region k (unitCube i),f.ρ j,f.j j⟩ (f.raw j) t x

theorem centered_eq {W : Set Space} (p : 0 < k) (m : MeasurableSet D)
    (s : SI.System W) (f : Signals) (g : Finset (Fin 3 → ℤ)) (t : ℝ) :
    centered k (meter k s) g (region k D) t = k^2 * s.meter.centered f g D (t/k) := by
  rw [centered,Thermal.centered,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c : Cube.Cell := ⟨unitCube i,s.meter.ρ j,s.meter.j j⟩
  have h := (cube_regular i).op.measurableSet
  simp only [mass_channel,current_channel,raw_channel]
  refine Eq.trans ?_ (amount p (m.inter h) t (centeredMoment c (s.meter.raw j)))
  exact integral_congr_ae (ae_of_all _ fun x => centered_at p c h _ t x)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
