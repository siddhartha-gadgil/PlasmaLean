/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLatitude

/-! # Constructing one all-time survey with no guarded launch region -/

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


open Balancing

/-- The same selection works independently of the choice of plant.
It depends on the measured SI trace and on the given coarse survey. -/
theorem Latitude.choose (a₀ : Latitude q x y u F δ)
    (th : Spatial.Thermal σ a.p P u) :
    ∃ q' : Survey v W B d D Λ, Refines q q' ∧ Verified q' x y u F ∧
      ∀ z ∈ Icc (0:ℝ) (resolutionCut Λ),
        Within (q'.Z z) (missed x σ (Operation.powers a.p P u) q'.k) Balancing.reserve := by
  let c := resolutionCut Λ
  have m := resolution_mem a₀.large
  have e := Ioc_subset_Icc_self m
  have s := q.tested.cuts.sub_E e
  let K := missed x σ (Operation.powers a.p P u) q.k
  have strict := strict_inner a₀.allow m a₀.width th a₀.int (a₀.level _ m le_rfl)
  have h : Anchor (Dilation.back (SI.light*Λ) ⁻¹' W) K (q.Z c) :=
    ⟨q.tested.cuts.reg _ e,s.trans (subset_closure.trans q.tested.wall),by
      rw [q.tested.cuts.size c e]; exact mul_pos m.1 q.tested.cuts.geometry.pos,strict⟩
  obtain ⟨a,b,w⟩ := nested_selection h (missed_blended x σ _ q.grid q.meas)
    (missed_bound x th _ q.grid s) (by norm_num) reserve_pos
  obtain ⟨Z,n,v,l⟩ := replace_lower q.tested.cuts m a₀.width (q.buffer a₀.large a₀.fit) b
  let q' : Survey _ _ _ _ _ _ := ⟨q.E,Z,q.k,
    ⟨n,q.tested.volume_eq,q.tested.lower,q.tested.upper,q.tested.wall⟩,
    q.grid,q.compact,q.inside,q.meas⟩
  have r : Refines q q' := ⟨rfl,rfl,v⟩
  exact ⟨q',r,a₀.refined r,fun z hz => w _ (l z hz)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
