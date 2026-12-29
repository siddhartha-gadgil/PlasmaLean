/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Density
public import PlasmaLean.Design.CircularMovingGraphWallL2Frame

/-! # The fixed positive angular weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}

theorem weight_pos (i : CurvedFace) (q : Plane) : 0 < weight i q :=
  mul_pos (jac_positive i.toClockFace q) (i.pos.trans_le (i.le q))

theorem weight_smooth (i : CurvedFace) : ContDiff ℝ 2 (weight i) :=
  i.area_smooth.mul i.an.contDiff

theorem weight_per (i : CurvedFace) : Periodic (weight i) := by
  have p : Periodic i.speed := by
    constructor
    · intro x y
      simpa using clock_periods i.vel (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using clock_periods i.vel (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  constructor <;> intro x y <;>
    simp [weight,i.area_periodic.first,i.area_periodic.second,p.first,p.second]

theorem weighted_square (i : CurvedFace) (h : Square f) : Square (weighted i f) :=
  mul_mem h (weight_smooth i).continuous

theorem cost (i : CurvedFace) (f : Label) :
    i.loadHalf f = ∑' k, halfWeight k * ‖loadCoeff (weighted i f) k‖^2 := by
  have coeff (k : FaceMode) :
      i.coefficients (i.density (i.loadNormalSpeed f)) k = loadCoeff (weighted i f) (-k) := by
    simp [ClockFace.coefficients,ClockFace.weighted,CurvedFace.density,CurvedFace.loadNormalSpeed,loadCoeff,
      weighted,weight,faceWave_neg,Pi.mul_def,mul_assoc,mul_comm,mul_left_comm]
  simp only [loadHalf,halfCost,coeff,loadCoeff_neg,Complex.norm_conj]

/-- Project the product with the geometric weight, then divide by the
same weight. The resulting heights are smooth enough for the estimate. -/
def truncate (i : CurvedFace) (f : Label) (S : Finset FaceMode) : Label :=
  fun q => approx (weighted i f) S q / weight i q

theorem truncate_smooth (i : CurvedFace) (f : Label) (S : Finset FaceMode) :
    ContDiff ℝ 1 (truncate i f S) :=
  (smooth S _).div ((weight_smooth i).of_le (by norm_num)) fun q => (weight_pos i q).ne'

theorem truncate_periodic (i : CurvedFace) (f : Label) (S : Finset FaceMode) :
    Periodic (truncate i f S) := by
  constructor
  · intro x y
    rw [truncate,truncate,(periodic S _).first,(weight_per i).first]
  · intro x y
    rw [truncate,truncate,(periodic S _).second,(weight_per i).second]

theorem weighted_truncate (i : CurvedFace) (f : Label) (S : Finset FaceMode) :
    weighted i (truncate i f S) = approx (weighted i f) S := by
  funext q
  exact div_mul_cancel₀ _ (weight_pos i q).ne'

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
