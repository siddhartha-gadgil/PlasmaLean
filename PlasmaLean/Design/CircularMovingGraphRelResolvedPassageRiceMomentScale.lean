/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentShape

/-! # The exact one-dimensional comparison integral -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


variable {B C H δ₀ δ a Z₀ : ℝ} {U : Set Space} {p r h : ℝ}

namespace Moment

def exponent (p : ℝ) := -(p⁻¹*(1/2))

theorem shape_one (v : 0 < p) (a : ℝ) (ha : 0 ≤ a) (x : ℝ) (hx : 0 ≤ x) :
    shape a p x = shape 1 p (x*a^p) := by
  simp only [shape,Real.mul_rpow hx (Real.rpow_nonneg ha p),
    Real.rpow_rpow_inv ha v.ne',one_mul,mul_comm _ a]

theorem power_form (v : 0 < p) (x : ℝ) (hx : 1 ≤ x) :
    shape 1 p x = x ^ exponent p := by
  have u := Real.one_le_rpow hx (inv_nonneg.mpr v.le)
  have i := zero_le_one.trans hx
  rw [shape,one_mul,max_eq_right u,one_div,Real.sqrt_eq_rpow,exponent,
    Real.rpow_neg i,Real.rpow_mul i]

theorem scaled (v : 0 < p) (l : 1 ≤ a) :
    a^p * unit a p = 1 + ∫ x in (1:ℝ)..a^p, x ^ exponent p := by
  have z := zero_le_one.trans l
  have e := Real.one_le_rpow l v.le
  have k (w : ℝ) (u : w ∈ Icc (0:ℝ) 1) : shape 1 p w = 1 := by
    simp only [shape,one_mul,max_eq_left (Real.rpow_le_one u.1 u.2 (inv_nonneg.mpr v.le)),
      Real.sqrt_one,div_self (by norm_num : (1:ℝ) ≠ 0)]
  have b := integ zero_le_one (shape_anti zero_le_one v)
  have c : IntervalIntegrable (shape 1 p) volume 1 (a^p) := by
    have f : AntitoneOn (shape 1 p) (Icc 1 (a^p)) := by
      intro x i y _ o
      simp only [shape,one_mul]
      exact one_div_le_one_div_of_le
        (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left ..)))
        (Real.sqrt_le_sqrt (max_le_max le_rfl
          (Real.rpow_le_rpow (zero_le_one.trans i.1) o (by positivity))))
    rw [← uIcc_of_le e] at f
    exact f.intervalIntegrable
  calc
    _ = a^p * ∫ x in (0:ℝ)..1, shape 1 p (x*a^p) := by
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact fun x h => shape_one v a z x h.1
    _ = ∫ x in (0:ℝ)..a^p, shape 1 p x := by
      rw [intervalIntegral.mul_integral_comp_mul_right,zero_mul,one_mul]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals b c]
      congr 1
      · have m : EqOn (shape 1 p) (fun _ => (1:ℝ)) [[0,1]] := by
          rw [uIcc_of_le zero_le_one]
          exact fun x q => k x q
        rw [intervalIntegral.integral_congr m,intervalIntegral.integral_const]
        simp
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le e]
      exact fun x h => power_form v x h.1

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
