/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerCells

/-! # The full plasma density error controlled uniformly by the pressure floor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {T S Φ : Space ≃ₜ Space}


namespace Euler

private theorem add_square {x y c a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hx : c * x^2 ≤ a*r) (hy : c * y^2 ≤ b*s) :
    c * (x+y)^2 ≤ (a+b)*(r+s) := by
  have h := mul_le_mul hx hy (mul_nonneg hc (sq_nonneg y)) (mul_nonneg ha hr)
  have t : (2*c*x*y)^2 ≤ (a*s + b*r)^2 := by
    nlinarith only [sq_nonneg (a*s - b*r),h]
  have l := (le_abs_self _).trans
    (abs_le_of_sq_le_sq t (add_nonneg (mul_nonneg ha hs) (mul_nonneg hb hr)))
  nlinarith only [hx,hy,l]

include u in
theorem volume_bound (w : Chart W V Φ) :
    (volume.real (core v.R v.z) + volume.real (Φ '' core v.R v.z)) +
      (volume.real (core v.S v.w \ core v.R v.z) +
        volume.real (Φ '' (core v.S v.w \ core v.R v.z))) ≤ 2 * volume.real W := by
  have fw : volume W ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt u.wall.cp.measure_lt_top).ne
  have h : core v.S v.w ⊆ W := subset_closure.trans u.gap
  have k : Φ '' core v.S v.w ⊆ W := (image_mono h).trans w.keep.subset
  have m : MeasurableSet (Φ '' core v.R v.z) :=
    Φ.toMeasurableEquiv.measurableSet_image.mpr v.dom.oi.measurableSet
  have d : volume (core v.S v.w) ≠ ⊤ := ne_top_of_le_ne_top fw (measure_mono h)
  have e : volume (Φ '' core v.S v.w) ≠ ⊤ := ne_top_of_le_ne_top fw (measure_mono k)
  rw [image_sdiff Φ.injective,measureReal_sdiff v.dom.nested v.dom.oi.measurableSet d,
    measureReal_sdiff (image_mono v.dom.nested) m e]
  linarith only [measureReal_mono h fw,measureReal_mono k fw]

end Euler

/-- The L¹ error in physical density, integrated over each of the two
material cells after their independent slips and the common graph motion. -/
def densityError (v : TraceVacuum l j A M G F) (T S Φ : Space ≃ₜ Space) :=
  (∫ y in Φ '' core v.R v.z, |density (T.trans Φ) y-1|) +
  (∫ y in (Φ '' core v.S v.w) \ (Φ '' core v.R v.z), |density (S.trans Φ) y-1|)

theorem Trial.advected_density (a : MaterialPath (core v.R v.z) T)
    (d : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) {γ : ℝ} (gγ : 1 < γ)
    (w : Motion i o Ψ W f g V Φ) (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    μ * min p q * (densityError v T S Φ)^2 ≤
      2 * volume.real W * (Trial.advected u a d z γ).internal V μ p q := by
  have h := a.density_bounds w.map (inner_side v) (mul_nonneg pm pp) gγ
  have k := d.density_bounds w.map (middle_side u) (mul_nonneg pm pq) gγ
  have hi := a.plasmaHeat_nonneg w.map (inner_side v) (mul_nonneg pm pp) gγ
  have ho := d.plasmaHeat_nonneg w.map (middle_side u) (mul_nonneg pm pq) gγ
  have ha := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left p q) pm) (sq_nonneg _)).trans h.2
  have hb := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right p q) pm) (sq_nonneg _)).trans k.2
  rw [Trial.advected_internal u a d z γ w,densityError,← image_sdiff Φ.injective]
  exact (Euler.add_square (by positivity) (by positivity) hi ho
    (mul_nonneg pm (le_min pp pq)) ha hb).trans
    (mul_le_mul_of_nonneg_right (Euler.volume_bound u w.map) (add_nonneg hi ho))

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
