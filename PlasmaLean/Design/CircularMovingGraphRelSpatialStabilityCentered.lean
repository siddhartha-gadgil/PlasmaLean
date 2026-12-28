/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCenterPoint

/-! # All-cut performance with one predetermined centre -/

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


variable {q' : Survey v W B d D Λ}

/-- Allow a common lower bound on the target for all surveyed runs. -/
theorem Latitude.enlarge (a : Latitude q x y u F δ) {g : ℝ} (j : Allowance F g) :
    ∃ δ', g/4 ≤ δ' ∧ Latitude q x y u F δ' := by
  rcases le_total (g/4) δ with s|s
  · exact ⟨δ,s,a⟩
  refine ⟨g/4,le_rfl,a.large,by rwa [show 4*(g/4) = g by ring],a.fit,a.width,a.core,a.edge,a.int,?_,?_⟩
  · exact fun z hz m t ht => (a.level z hz m t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith only [s]) measureReal_nonneg)
  exact fun z hz t ht => (a.band z hz t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [s]) measureReal_nonneg)

theorem Planned.performance (plan : Planned q q' b) (a₀ : Latitude q x y u F δ)
    {g : ℝ} (j : Allowance F g) (m : UnitEstimate q x y u (g/4)) (f : Flat u b)
    (inside : b ∈ scaledInner v Λ)
    (clear : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    {δ₀ : ℝ} (k : Small q x y u δ₀) (th : Spatial.Thermal σ a.p P u)
    (ha : a.Sharp) (b : σ.maxCount ≤ F) (p : tol ≤ 0.021)
    (h : Observed q'.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q'.k
      (SI.light*Λ) tol electric l') (powers : Powers q' x y l') : Successful q' x y ha l' := by
  obtain ⟨ξ,hξ,w⟩ := a₀.enlarge j
  obtain ⟨P,a,r⟩ := plan.layout
  have z := w.refined plan.refines
  have all (y') (hy : y' ∈ Ioc (0:ℝ) 1) :
      Inventories q' l' (x.reference ha) (y.reference ha) y' := by
    apply (plan.refines.small k).inventories h th ha hy
    rcases le_total (resolutionCut Λ) y' with e|e
    · exact z.2 y' hy e
    apply w.allow.approved hy
    intro t ht
    have l := resolution_mem w.large
    have unit (z) (hz : z ∈ q.Z (resolutionCut Λ)) := (m t ht z hz).trans
      (mul_le_mul_of_nonneg_right hξ measureReal_nonneg)
    exact a.mean w.pos gap_nonneg
      ((w.int _ ht).mono_set (q.tested.cuts.sub_E (Ioc_subset_Icc_self l)))
      (w.level _ l le_rfl _ ht) (fun z hz _ => unit z hz)
      (f.point inside clear ht w.pos (unit _ plan.inside)) (r _ ⟨hy.1.le,e⟩)
  have e := powers.errors (z.1.diagnostics th b h ha) all
  exact ⟨powers,fun _ ht => powers.reserve ha ht,e,
    inventories_transport h.ledger.toCutBalances all,h.performance p e⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
