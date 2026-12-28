/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityInstrumented

/-! # Nested physical control volumes fixed before the perturbation -/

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

open Cuts PhaseData Contract

/-- Physical cuts and the prescribed lattice. One choice works for all
perturbed trajectories at the same spatial scale. -/
structure Survey (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W B : Set Space)
    (d D Λ : ℝ) where
  E : Set Space
  Z : ℝ → Set Space
  k : Finset (Fin 3 → ℤ)
  tested : Observes (core v.R v.z) (core v.S v.w) W B d D (SI.light*Λ) E Z
  grid : Grid E (Dilation.back (SI.light*Λ) ⁻¹' W) k
  compact : IsCompact (cthickening (SI.light*13) (scaledOuter v (SI.light*Λ)))
  inside : cthickening (SI.light*13) (scaledOuter v (SI.light*Λ)) ⊆ E
  meas : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' W)

theorem surveys (w : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁) :
    ∃ B, Regular B ∧ closure B ⊆ core v.R v.z ∧ ∃ d D : ℝ, 0 < d ∧ d < D ∧
      ∀ᶠ Λ : ℝ in atTop, Nonempty (Survey v W B d D Λ) := by
  obtain ⟨B,b,s,d,D,pd,h,obs⟩ := wall_observations w
  obtain ⟨g,z⟩ := Burn.Operating.matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    ⟨_,w.pressure.2.1⟩ (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have i := g.inner
  have a := g.outer
  rw [z.total] at p
  rw [z.fraction] at i a
  have k := grid_clearance (B:=B) (C:=D) (regular_core v.dom.inner v.dom.ci)
    (regular_core v.dom.outer v.dom.co) (by simpa using (lt_div_iff₀ p).mp i)
    ((div_lt_one p).mp a) w.wall.op w.gap pd (SI.light*13)
    (mul_nonneg Spatial.light_pos.le (by norm_num))
  have m : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  refine ⟨B,b,s,d,D,pd,h,?_⟩
  filter_upwards [m.eventually obs,m.eventually k] with Λ o h
  obtain ⟨E,Z,t⟩ := o
  obtain ⟨⟨k,gr⟩,cp,i⟩ := h E Z t
  exact ⟨⟨E,Z,k,t,gr,cp,i,w.wall.op.measurableSet.preimage
    (by unfold Dilation.back; fun_prop)⟩⟩

variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}

/-- Recording uses the given solution and a single plant. -/
theorem Instrumented.record (h : Instrumented r' W u σ F) (q : Survey v W B d D Λ)
    (p : tol ≤ 1) (electric : ℝ → ℝ → ℝ) {w : Burn.Operating.Plant} (safe : w.Safe) :
    ∃ l, Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l :=
  observe q.tested.cuts (subset_closure.trans q.tested.wall) q.meas q.grid h.sources h.launch p
    q.compact q.inside h.vacuum _ electric safe

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
