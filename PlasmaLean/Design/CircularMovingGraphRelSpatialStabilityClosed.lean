/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySix

/-! # Closed-time phase control by weak limits of regular slices -/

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

open Pulse.Every

variable {B : Pulse.Weight → ℝ → ℝ} {h : Phase → ℝ} {D : Set Space} {b₀ : ℝ}

theorem slice_lp (sh : MemLp h 2 ν) {t : ℝ} {f : Phase → ℝ} (l : Every.Slice h B t f) :
    MemLp f 2 ν := sh.mono' l.meas.aestronglyMeasurable
      (l.bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)

/-- A single Hilbert-space error bound at almost every time extends
to the entire closed interval. The centre of the ball may move with
the reference pulse. -/
theorem closed (ref : ReferenceCell a s P 10 L Y V')
    (md : MeasurableSet D) (fd : volume D ≠ ⊤) (ih : Integrable h ν) (sh : MemLp h 2 ν)
    (cb : ∀ φ, Pulse.Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → ContinuousOn (B φ) (Icc 0 10))
    (ae : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∃ f, Every.Slice h B t f ∧
      (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ b₀)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∃ f, Every.Slice h B t f ∧ (∫ z, (f z - homogeneous Y t z)^2 ∂slabMeasure D L) ≤ b₀ := by
  obtain ⟨f,k,w,g,lim,pair,d⟩ := close (by norm_num) ih sh cb ae ht
  have := slab_finite fd L
  obtain ⟨C,p⟩ := homogeneous_reg ref
  have l : Paired (slabMeasure D L) (fun n => homogeneous Y (w n)) (homogeneous Y t) := by
    apply paired_of_bounded (C:=C) (fun n => (p _).1) (fun n => (p _).2)
    intro z
    exact ((ref.smooth z.2.1).continuous.tendsto _).comp
      (lim.prodMk_nhds (tendsto_const_nhds (x:=z.2.2)))
  have m : MeasurableSet (D ×ˢ allSlots L) :=
    md.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  have j (n) : MemLp (g n) 2 (slabMeasure D L) := (slice_lp sh (d n).1).restrict _
  have i : MemLp f 2 (slabMeasure D L) := (slice_lp sh k).restrict _
  have v := (pair.restrict m).sub l j (fun n => homogeneous_lp ref fd (w n)) i
    (homogeneous_lp ref fd t)
  exact ⟨f,k,v.square (fun n => (j n).sub (homogeneous_lp ref fd (w n)))
    (i.sub (homogeneous_lp ref fd t)) (fun n => (d n).2)⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
