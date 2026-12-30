/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentStretch

/-! # Controlling all powers from a fixed short window -/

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

variable {f g : ℝ → ℝ} {V d c₁ c₂ : ℝ}

theorem compare (u : d ∈ Ioc (0:ℝ) 1) (v : 1 ≤ V)
    (a : AntitoneOn f (Icc 0 V)) (p : 0 ≤ f V)
    (b : AntitoneOn g (Icc 0 1)) (q : 0 ≤ g 1)
    (e : 0 ≤ c₁) (k : 0 ≤ c₂)
    (y : ∀ x ∈ Ioc (0:ℝ) d, f x ∈ Icc (c₁*g x) (c₂*g x)) :
    (∫ x in (0:ℝ)..V, f x) ∈
      Icc ((d*c₁)*(∫ x in (0:ℝ)..1, g x)) ((V/d*c₂)*(∫ x in (0:ℝ)..1, g x)) := by
  have o := u.1
  have i := integ o.le (a.mono (Icc_subset_Icc_right (u.2.trans v)))
  have j := integ o.le (b.mono (Icc_subset_Icc_right u.2))
  have x := intervalIntegral.integral_mono_on_of_le_Ioo o.le (j.const_mul c₁) i
    (fun x h => (y x ⟨h.1,h.2.le⟩).1)
  have z := intervalIntegral.integral_mono_on_of_le_Ioo o.le i (j.const_mul c₂)
    (fun x h => (y x ⟨h.1,h.2.le⟩).2)
  rw [intervalIntegral.integral_const_mul] at x z
  constructor
  · refine le_trans ?_ (x.trans (trim o.le (u.2.trans v) a p))
    have w := mul_le_mul_of_nonneg_left (stretch o u.2 b) e
    calc
      _ ≤ (c₁ * ((1 / d) * ∫ x in (0:ℝ)..d, g x)) * d := by
        rw [mul_comm d c₁, mul_right_comm]
        exact mul_le_mul_of_nonneg_right w o.le
      _ = _ := by field_simp
  rw [mul_assoc]
  exact (stretch o (u.2.trans v) a).trans
    (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left (trim o.le u.2 b q) k))
      (by positivity))

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
