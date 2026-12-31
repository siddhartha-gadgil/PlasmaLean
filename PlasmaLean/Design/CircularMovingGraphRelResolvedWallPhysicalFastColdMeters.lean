/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdUpper
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdTemper
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthSI

/-! # A pressure-matched layer width in metres -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

open Contract Burn Cuts Mild.Pulse.Spatial

variable {A B δ Z : ℝ} {b : Family J x (chargeUnit Gyro.epsVac) M 10}

theorem width_si (i : 0 ≤ R) (a : 0 ≤ A) (k : 0 ≤ B)
    (e : 2*R*(A/28.8)*(4*0.000747/127) ≤ Z) :
    SI.light * current_width R A B (chargeUnit Gyro.epsVac) ≤ Z*B := by
  have q := charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac])
  have t := charge_scale.2
  rw [div_lt_iff₀ (by positivity)] at t
  have l : SI.light / chargeUnit Gyro.epsVac ≤ 4*0.000747/127 :=
    (div_le_iff₀ q).mpr (by linarith only [t])
  have h := (mul_le_mul_of_nonneg_left l
    (show 0 ≤ 2*R*(A/28.8) from by positivity)).trans e
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h k)
  unfold current_width
  ring

/-- The same weights and stress work throughout this range, even if
the width and dilation are chosen after fixing the jump bound. -/
theorem Fixed.meters (f : Fixed b W D δ) (h : Scale cold C) (p : ElectronRadius x R)
    (a : C < A) (k : 0 < B) (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B)
    (e : 2*R*(A/28.8)*(4*0.000747/127) ≤ Z) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε, SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ Z*B) ∧
      (∀ w Λ : ℝ, Z*B ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε → Nonempty (Loaded b W D w Λ)) := by
  have q := charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac])
  have r := (by norm_num : (0:ℝ) < 100).trans_le p.1
  have c := width_si r.le (h.pos.trans a).le k.le e
  obtain ⟨ε,t,i⟩ := f.price_upper q h p a k m
  refine ⟨ε,t,fun r s => (mul_le_mul_of_nonneg_left (i r s) light_pos.le).trans c,?_⟩
  intro w Λ l pl j
  have o := le_of_mul_le_mul_left (c.trans l) light_pos
  have pw := (current_width_pos (h.pos.trans a) k q r).trans_le o
  exact f.load pw pl (j.trans t.2) ((i _ ⟨div_pos pw pl,j⟩).trans o)

/-- An unconditional numerical coefficient for any calibrated preparation.
This controls the smoothing radius, not the full size of the device. -/
theorem Fixed.meters_all (f : Fixed b W D δ) (k : 0 < B)
    (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε, SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ 0.0248*B) ∧
      (∀ w Λ : ℝ, 0.0248*B ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε →
        Nonempty (Loaded b W D w Λ)) :=
  f.meters (A:=62) scale_cold (radius_electron x) (by norm_num) k m (by norm_num)

/-- With the 34 keV cutoff on the prepared electrons. -/
theorem Fixed.meters_sharp (f : Fixed b W D δ) (s : v.a.Sharp) (k : 0 < B)
    (m : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε, SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ 0.0193*B) ∧
      (∀ w Λ : ℝ, 0.0193*B ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε →
        Nonempty (Loaded b W D w Λ)) :=
  f.meters (A:=62) scale_cold (radius_sharp x s) (by norm_num) k m (by norm_num)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
