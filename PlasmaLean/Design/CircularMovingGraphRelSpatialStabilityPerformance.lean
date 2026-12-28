/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityChoose
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFreedom

/-! # No-guard performance with one trace-dependent spatial refinement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- All assertions apply on the very same SI pulse and measured
ledger, including the original all-cut transport and performance
predicates at the specified thresholds. -/
structure Successful (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (ha : a.Sharp) (l : PulseHistory 10) : Prop where
  powers : Powers q x y l
  reserve : ∀ t ∈ Retain.I, 0.00038*Fusion.keV*q.tested.cuts.geometry.count q.ρ*t ≤
    Fusion.alphaEnergy/Fusion.fusionEnergy*l.fusion.total t - (l.volume 1).alphaDep.total t
  margins : Retain.SpatialErrors q.tested.cuts.geometry (x.reference ha) (y.reference ha) q.ρ l
  transport : FinitePulseTransport (Retain.spatialTarget q.tested.cuts.geometry) l
  performance : FinitePulsePerformance (Retain.spatialTarget q.tested.cuts.geometry) l

/-- The spatial refinement is chosen once before the plant and
before reading out any particular time or label. The choice uses
the whole measured trace. -/
theorem Latitude.performance (g : Latitude q x y u F δ)
    {δ₀ : ℝ} (k : Small q x y u δ₀) (th : Spatial.Thermal σ a.p P u)
    (ha : a.Sharp) (b : σ.maxCount ≤ F) (p : tol ≤ 0.021) :
    ∃ q' : Survey v W B d D Λ, Refines q q' ∧
      ∀ {electric : ℝ → ℝ → ℝ} {l : PulseHistory 10},
        Observed q'.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q'.k
          (SI.light*Λ) tol electric l →
        Powers q' x y l → Successful q' x y ha l := by
  obtain ⟨q',r,j,h⟩ := g.choose th
  refine ⟨q',r,?_⟩
  intro electric l m w
  have all (z) (hz : z ∈ Ioc (0:ℝ) 1) :
      Inventories q' l (x.reference ha) (y.reference ha) z := by
    rcases le_total (resolutionCut Λ) z with y|y
    · exact (r.small k).inventories m th ha hz (j.2 z hz y)
    have i : z ≤ q'.tested.cuts.geometry.θ := by rw [r.geometry]; exact y.trans g.width
    exact Balancing.within_inner th m ha hz i (h z ⟨hz.1.le,y⟩)
  have e := w.errors (j.1.diagnostics th b m ha) all
  exact ⟨w,fun _ ht => w.reserve ha ht,e,
    inventories_transport m.ledger.toCutBalances all,m.performance p e⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
