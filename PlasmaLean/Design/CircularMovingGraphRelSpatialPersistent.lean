/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMarked

/-! # Persistence of both marked current-free surfaces on the full kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract



open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open MeteredRun Vacuum

variable {p : Poly} {u₁ u₂ : InteriorSeed p}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}
    {m : Marked u₁ u₂ (v.field H) (core v.R v.z)}

/-- The very same two embedded tori and every loop marking satisfy C1
on every time slice. No continuity of weak fields across a sheet is used. -/
theorem Marked.Clear.persist (q : m.Clear (SI.light*Λ)) (he : 0 < ε) (pl : 0 < Λ)
    (d : r.Undisturbed) {t : ℝ} (ht : t ∈ Icc 0 10) (φ ψ : ℝ) :
    let D := SI.light*Λ
    EmbeddedCurrentFreeTransform (permeability ε) (r.system.B t)
      {⟨D • m.R,D • m.z,u₁.ι,φ⟩,⟨D • m.S,D • m.w,u₂.ι,ψ⟩} 0 (1/3) := by
  intro D
  let S : Set SurfaceData := {⟨D • m.R,D • m.z,u₁.ι,φ⟩,⟨D • m.S,D • m.w,u₂.ι,ψ⟩}
  have a : EmbeddedCurrentFreeTransform (permeability ε) (r.system.B 0) S 0 (1/3) := by
    rw [d.1.2]
    exact Amplitude.transform
      (fun μ pm => dilate_transform (m.current μ φ ψ pm) (mul_pos light_pos pl)) he
  apply transform_local a
  intro b hb z
  apply (d.near pl ht ?_).2
  rcases hb with rfl|hb
  · exact (q.1 (mem_range_self z)).2
  have h : b = ⟨D • m.S,D • m.w,u₂.ι,ψ⟩ := hb
  subst b
  exact (q.2.1 (mem_range_self z)).2

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
