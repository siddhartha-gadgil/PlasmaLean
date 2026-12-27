/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallVariationFamily
public import PlasmaLean.Design.CircularMovingGraphRelThermalController

/-! # Simultaneous ideal wall variations and relativistic pressure calibration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open Bath.Burn.Rel

/-- A single choice of the magnet works for every admissible pair of
homogeneous pressure stocks, even at distinct times in the two regions.
The kinetic realization of the stocks is separate. -/
theorem coil_rel_wall (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WeakCoilFamily μ 512696.52288 461426.870592 τ
      (fun v H => VariationalWall μ 512696.52288 461426.870592 b v H ∧
        ∀ s t : PressureStock, AtPressure μ (s.pascal (10^20)) (t.pascal (9*10^19)) v H) := by
  obtain ⟨C,hc,hd⟩ := variational_wall_choice hp (p := 512696.52288) (q := 461426.870592)
    (by norm_num) (by norm_num) pb
  refine coil_weak_select μ _ _ τ hp (by norm_num) (by norm_num) pt hc
    (hd.and_pressure (extra := fun v H => ∀ s t : PressureStock,
      AtPressure μ (s.pascal (10^20)) (t.pascal (9*10^19)) v H) ?_)
  intro K l j A B D E v H h s t
  obtain ⟨x,y,_⟩ := PressureStock.pressure_gap s t
  rwa [x,y]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
