/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyStock

/-! # A fixed momentum band for every unchanged spatial patch -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

/-- Neither the full-density nor the reduced-density reference law depends on the
patch width. The same band works in both regions, even when the patch meets both. -/
theorem local_band (h : Chamber d L hi) (g : Isotropic d L hi Y) (cover : Covers b y)
    (f : L ≤ F) (mw : MeasurableSet W) (i : Fin 4) (n : Space) (hn : n ≠ 0) :
    ∃ B : Set Space, MeasurableSet B ∧ Bornology.IsBounded B ∧
      (∃ κ > (0:ℝ), ∀ p ∈ B, κ ≤ ‖p‖ ∧ κ ≤ |⟪p,n⟫|) ∧
      ∀ t ∈ Icc (1:ℝ) 10, ∀ᵐ z : Space, z ∈ (expand Λ W)ᶜ ∩ scaledOuter v.v Λ →
        0.0005 ≤ ∫ p in B, Y t (z,i.castSucc.castSucc,p) := by
  obtain ⟨a⟩ := radials b cover h.room f hi
  have m : MeasurableSet (expand Λ W)ᶜ := (mw.preimage (by fun_prop)).compl
  have k := Sharp.inner_meas v Λ
  have o := (Sharp.outer_meas v Λ).diff k
  have l := h.localize g (a.cfg.ref a.shared.inner le_rfl) (m.inter k)
    (ae_of_all _ fun _ e => core_seed d _ e.2 e.1 _)
  have r := h.localize g (a.cfg.ref a.shared.outer le_rfl) (m.inter o)
    (ae_of_all _ fun _ e => shell_seed d _ e.2 e.1 _)
  obtain ⟨B,z⟩ := band n hn a.R a.A
  refine ⟨B,z.meas,z.bounded,z.lower,?_⟩
  intro t ht
  have u : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (l t u),
    Measure.ae_ae_of_ae_prod (r t u)] with w p q
  intro s
  by_cases j : w ∈ scaledInner v.v Λ
  · refine (z.stock a.shared.inner i ht).trans_eq (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (species_ae p i.castSucc.castSucc)] with _ e
    exact (e ⟨s.1,j⟩).symm
  refine (z.stock a.shared.outer i ht).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (species_ae q i.castSucc.castSucc)] with _ e
  exact (e ⟨s.1,s.2,j⟩).symm

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
