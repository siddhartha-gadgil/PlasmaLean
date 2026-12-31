/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNestedUpper
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeak

/-! # Nested-receiver bound for continuous kinetic weights -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

variable {δ : ℝ}

theorem of_gap (r : Physical d L hi α K) (n : ∀ i, 0 ≤ α i) (f : L ≤ F)
    (p : t ∈ Icc (0:ℝ) 10) (a : MeasurableSet A) (v : volume A ≠ ⊤)
    (c : Convex ℝ A) (j : Continuous q) (u : ∀ p ∈ band, 0 ≤ q p)
    (m : MeasurableSet U) (b : separated U A δ) (l : 0 ≤ δ) :
    exit r A q t ≤ emitted r A q (max 0 (t-δ)) + emitted r (A \ U) q t := by
  obtain ⟨Z,i,src⟩ := source_finite r n f
  have e := screen_mem a v (j.measurable.indicator band_meas) (band_mem j)
  have e' := screen_mem (a.diff m) (ne_top_of_le_ne_top v (measure_mono sdiff_subset))
    (j.measurable.indicator band_meas) (band_mem j)
  have g (x : Space) : 0 ≤ band.indicator q x := by
    by_cases w : x ∈ band
    · rw [indicator_of_mem w]
      exact u x w
    rw [indicator_of_notMem w]
  have k := late_budget r src a e.coeFn_toLp g e'.coeFn_toLp b l p
    (i.mono_set (Ioc_subset_Ioc_right p.2))
  have p' : max 0 (t-δ) ∈ Icc (0:ℝ) 10 :=
    ⟨le_max_left ..,max_le (by norm_num) ((sub_le_self t l).trans p.2)⟩
  rw [count_actual r a e.coeFn_toLp _ p src,count_emitted r a e.coeFn_toLp p' src,
    count_emitted r (a.diff m) e'.coeFn_toLp p src,
    actual_band,emitted_band,emitted_band] at k
  rw [exit_eq r c]
  exact k

theorem early_residual (o : Charged.Readings r y η) (n : ∀ i, 0 ≤ α i) (f : L ≤ F)
    (p : t ∈ Icc (0:ℝ) 10) (a : MeasurableSet A) (v₀ : volume A ≠ ⊤)
    (c : Convex ℝ A) (m : MeasurableSet U)
    (j : scaledOuter v.v Λ ⊆ U) (w : expand Λ W ⊆ U)
    (b₀ : separated U A δ) (l : 0 ≤ δ) :
    exit r A (fun _ => 1) t ≤
      Stability.burn v.a.p b.P r.cells univ (max 0 (t-δ)) + η*t := by
  have k := of_gap r n f p a v₀ c (q:=fun _ => 1) continuous_const
    (fun _ _ => zero_le_one) m b₀ l
  rw [count_source,count_source] at k
  have i : max 0 (t-δ) ∈ Icc (0:ℝ) 10 :=
    ⟨le_max_left ..,max_le (by norm_num) ((sub_le_self t l).trans p.2)⟩
  have g := Charged.burn_mono r (subset_univ A) i
  have e := Charged.burn_mono r (show A \ U ⊆ Uᶜ from sdiff_subset_compl _ _) p
  have u := exterior o m j w p
  have z : Stability.burn v.a.p b.P r.cells univ t = Stability.burn v.a.p b.P r.cells U t +
      Stability.burn v.a.p b.P r.cells Uᶜ t := by
    have h := Charged.split_meter r (Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box) p m univ
    rw [inter_univ,inter_univ] at h
    exact h
  refine k.trans (add_le_add ?_ ?_)
  · rw [Stability.burn,intervalIntegral.integral_of_le i.1] at g
    exact g
  have h : Stability.burn v.a.p b.P r.cells (A \ U) t ≤ η*t := by linarith only [e,u,z]
  rw [Stability.burn,intervalIntegral.integral_of_le p.1] at h
  exact h

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
