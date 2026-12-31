/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronNested

/-! # Lower bound on release time for internally generated neutrons -/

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

theorem late_budget (r : Physical d L hi α K)
    (src : ∀ s ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells s) (Z s))
    (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q) (j : ∀ p, 0 ≤ q p)
    {P : Cloud} (v : ⇑P =ᵐ[volume] screen (A \ U) q)
    (b : separated U A δ) (l : 0 ≤ δ) (p : t ∈ Icc (0:ℝ) 10)
    (i : IntegrableOn Z (Ioc 0 t)) :
    count (gate a R true t) Z t ≤ count (fun _ => R) Z (max 0 (t-δ)) +
      count (fun _ => P) Z t := by
  have g := count_int (gate_cont a R true t) (gate_norm a e true t) i
  have m := count_int (G:=fun _ => R) continuous_const (fun _ => le_rfl) i
  have n := count_int (G:=fun _ => P) continuous_const (fun _ => le_rfl) i
  let B := Ioc 0 (max 0 (t-δ))
  have d : B ⊆ Ioc (0:ℝ) t := Ioc_subset_Ioc_right (max_le p.1 (sub_le_self _ l))
  let H := fun s : ℝ => ⟪R,neutron (Z s)⟫
  let M := fun s : ℝ => ⟪P,neutron (Z s)⟫
  have h : IntegrableOn (B.indicator H) (Ioc (0:ℝ) t) := m.indicator measurableSet_Ioc
  have o : count (fun _ => R) Z (max 0 (t-δ)) + count (fun _ => P) Z t =
      ∫ s in Ioc (0:ℝ) t, B.indicator H s + M s := by
    rw [integral_add h n, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr d]
    rfl
  rw [o,count,integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_mono_ae (g.mono_set Ioo_subset_Ioc_self)
    ((h.add n).mono_set Ioo_subset_Ioc_self) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s u
  have y := src s ⟨u.1.le,u.2.le.trans p.2⟩
  by_cases k : s ∈ B
  · have w : 0 ≤ M s := by
      unfold M
      rw [MeasureTheory.L2.inner_def]
      simp only [RCLike.inner_apply,conj_trivial]
      apply integral_nonneg_of_ae
      filter_upwards [active r y,v] with z o r
      rw [r]
      exact mul_nonneg o.1 (by unfold screen; split; exact j _; exact le_rfl)
    rw [indicator_of_mem k]
    exact (bounds r y a e j t).2.trans (le_add_of_nonneg_right w)
  rw [indicator_of_notMem k,zero_add]
  exact late r y a e j v b (le_of_not_ge fun h => k ⟨u.1,h.trans (le_max_right ..)⟩) u.2

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
