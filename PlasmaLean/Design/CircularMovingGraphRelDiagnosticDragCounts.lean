/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragBand

/-! # Robust strict channel contrast at each birth mark -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {t τ c e : ℝ} {g E F : ℝ → ℝ}

/-- A decrease in birth rate at fixed mark gives a nondecreasing profile
in age. This yields a strict observable gap even if the upper channel is empty. -/
theorem fixed_mark (p : 0 < τ) (q : c ∈ Icc 300 700) (r : e ∈ Ioo 1700 6100)
    (s : 1.10 * τ ≤ t) (j : History g t)
    (hi : Resolution τ c e t E) (lo : Resolution τ c e t F) :
    0 ≤ count t 1500 E g ∧
    0.244 * count t 1500 E g < 0.675 * (count t 350 F g - count t 1500 E g) := by
  refine ⟨setIntegral_nonneg measurableSet_Ico (fun _ h => j.nn 1500 E h),?_⟩
  have w := uniform p q r s
  have a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 300) q.1
  have b := lt_trans (by norm_num : (0:ℝ) < 1700) r.1
  have x : (0:ℝ) < 1300 := by norm_num
  have y : (0:ℝ) < 550 := by norm_num
  have up : ∀ u ∈ Ico 0 t, 1500 < E u → u < τ * cross c e 1300 := by
    intro u h v
    apply (above p a b x).mp
    linarith only [v,(abs_le.mp (hi.error u h)).2]
  have i := count_upper w j hi.measurable up
  have l := count_lower (y:=1500) (z:=350) w j hi.measurable lo.measurable
    (by
      intro u h v
      linarith only [v,(abs_le.mp (hi.error u h)).2,(abs_le.mp (lo.error u h)).1])
    (by
      intro u h
      have d : u ∈ Ico 0 t :=
        ⟨w.first.le.trans h.1,h.2.trans_le w.inside⟩
      refine ⟨?_,not_lt.mp (fun v => (up u d v).not_ge h.1)⟩
      have k := h.2
      rw [← mul_add,cross_add a b x y] at k
      linarith only [(above p a b y).mpr k,(abs_le.mp (lo.error u d)).1])
  linarith only [i,l,mul_lt_mul_of_pos_right w.gap (j.pos _ w.mem)]

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
