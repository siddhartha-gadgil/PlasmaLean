/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentIntegral

/-! # The normalized moment with optional terminal censoring -/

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

/-- Power moment with terminal gaps counted at ten seconds and discounted by
the fraction w.  Taking w = 1 removes them from numerator and denominator. -/
def dirMoment (P : Measure Kinetic.Book) (A : Set Space) (σ w p : ℝ) :=
  ((∫ z, powered A σ p z ∂P) - (10:ℝ)^p * (w*dirLag P A σ 10)) /
    (dirTraffic P A σ - w*dirLag P A σ 10)

theorem ClockData.moment_eq (h : ClockData P A i) (s : |σ| = 1) (u : 0 < p) (w : ℝ) :
    dirMoment P A σ w p =
      ∫ x in (0:ℝ)..(10:ℝ)^p, dirFraction P A σ w (x ^ p⁻¹) := by
  have a : AntitoneOn (fun x : ℝ => dirLag P A σ (x ^ p⁻¹)) (Icc 0 ((10:ℝ)^p)) :=
    fun _ r _ _ o => h.dir_anti s (Real.rpow_le_rpow r.1 o (by positivity))
  rw [← uIcc_of_le (by positivity : (0:ℝ) ≤ 10^p)] at a
  have j := a.intervalIntegrable (μ:=volume)
  unfold dirMoment dirFraction
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub j intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,(h.power_integral s u).2]

theorem Directed.frac_anti (h : Directed P A U i ℓ a B C δ Z₀)
    (s : |σ| = 1) (k : 1 ≤ a*δ) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) :
    Antitone (dirFraction P A σ w) := by
  intro x y l
  exact div_le_div_of_nonneg_right
    (sub_le_sub (h.dir_anti s l) le_rfl) (h.means s k v).1.le

theorem Directed.frac_pos (h : Directed P A U i ℓ a B C δ Z₀)
    (s : |σ| = 1) (k : 1 ≤ a*δ) {w : ℝ} (v : w ∈ Icc (0:ℝ) 1) (u : r ≤ 10) :
    0 ≤ dirFraction P A σ w r := by
  apply div_nonneg _ (h.means s k v).1.le
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (dir_nonneg _ _ _ _) v.2).trans (h.dir_anti s u))

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
