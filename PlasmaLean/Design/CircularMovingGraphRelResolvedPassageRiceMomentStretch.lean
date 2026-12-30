/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceMomentFinite

/-! # A monotone integral on two scales -/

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

variable {f g : ℝ → ℝ} {u v d c₁ c₂ : ℝ}

theorem integ (l : 0 ≤ d) (a : AntitoneOn f (Icc 0 d)) :
    IntervalIntegrable f volume 0 d := by
  rw [← uIcc_of_le l] at a
  exact a.intervalIntegrable

theorem stretch (o : 0 < u) (q : u ≤ v) (a : AntitoneOn f (Icc 0 v)) :
    (∫ x in (0:ℝ)..v, f x) ≤ (v/u) * ∫ x in (0:ℝ)..u, f x := by
  have r := o.trans_le q
  have l : 1 ≤ v/u := (one_le_div o).mpr q
  have e : u*(v/u)=v := by field_simp
  have g (x) (i : x ∈ Icc 0 u) : x*(v/u) ∈ Icc 0 v :=
    ⟨mul_nonneg i.1 (by positivity),(mul_le_mul_of_nonneg_right i.2 (by positivity)).trans_eq e⟩
  have w : AntitoneOn (fun x : ℝ => f (x*(v/u))) (Icc 0 u) := by
    intro x i y j p
    exact a (g x i) (g y j) (mul_le_mul_of_nonneg_right p (by positivity))
  have m := a.mono (Icc_subset_Icc_right q)
  have b := intervalIntegral.integral_mono_on o.le (integ o.le w) (integ o.le m)
    (fun x i => a (Icc_subset_Icc_right q i) (g x i) (le_mul_of_one_le_right i.1 l))
  have j := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ v/u)
  rwa [intervalIntegral.mul_integral_comp_mul_right,zero_mul,e] at j

theorem trim (r : 0 ≤ u) (q : u ≤ v) (a : AntitoneOn f (Icc 0 v)) (p : 0 ≤ f v) :
    (∫ x in (0:ℝ)..u, f x) ≤ ∫ x in (0:ℝ)..v, f x := by
  have z := r.trans q
  refine intervalIntegral.integral_mono_interval le_rfl r q ?_ (integ z a)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x h
  exact p.trans (a (Ioc_subset_Icc_self h) (right_mem_Icc.mpr z) h.2)

end Moment

end Encounter
end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
