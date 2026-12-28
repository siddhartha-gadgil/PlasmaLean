/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsChannel

/-! # Full spatial support control for anisotropic momentum windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Device
open Gross.Windows Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


/-- The weighted current need not vanish in the homogeneous core.
Enlarge its compact support from the transition collar to include
the entire occupied core. -/
theorem Record.momentum_region (_rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) (w : Space → ℝ) :
    ∃ A, Gross.Clock.Window p.E (Dilation.back (SI.light*Λ) ⁻¹' d.W) A
      (Gross.Windows.flow r.system i w) := by
  let U := Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w
  let A := cthickening (SI.light*13) U
  have m : collar d.v (SI.light*Λ) (SI.light*13) ⊆ A := by
    rw [MeteredRun.collar,show A = cthickening (SI.light*13) U from rfl,← cthickening_closure (s:=U)]
    exact cthickening_subset_of_subset _ (union_subset (frontier_subset_closure.trans
      (closure_mono (preimage_mono (subset_closure.trans d.v.nested)))) frontier_subset_closure)
  have u : U ⊆ A := self_subset_cthickening U
  refine ⟨A,p.labels.cuts.reg_E,subset_closure.trans p.labels.wall,
    p.labels.cuts.reg_E.bd.isCompact_closure.of_isClosed_subset
      isClosed_cthickening (p.buffer.trans subset_closure),p.buffer,?_⟩
  intro t ht
  filter_upwards [r.valid.locality.clear t ht] with z h hz
  obtain ⟨j,k⟩ := collar_iff.mp (fun e => hz (m e))
  exact Gross.Windows.vacuous ((h j k).outside (fun e => hz (u e))).empty i w

theorem Record.momentum_paths (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) {w : Space → ℝ} (a : ContDiff ℝ ∞ w) (n : ∀ p, 0 ≤ w p) :
    Gross.Windows.Histories p.E r.system i w := by
  obtain ⟨_,m⟩ := rec.momentum_region i w
  exact Gross.Windows.histories rec.admitted.energy.1 m a n

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
