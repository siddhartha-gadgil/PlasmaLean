/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTiny

/-! # Tiny regular cuts in each realized pulse -/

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
open Gross CoilControl.SmoothBoundary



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


/-- Every interior location admits arbitrarily small auxiliary regular
toroidal cuts with arbitrarily large gross fractions. These geometric
copies need not be magnetic surfaces or labels of the selected plan. -/
theorem Record.tiny_cuts (rec : d.Record p o draw E₀ B₀ Z F r)
    {u : Space} (hu : u ∈ quietCore d.v (SI.light*Λ)) (M : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      let T := resize u δ '' core d.v.S d.v.w
      let F := resize u δ ∘ torusMap d.v.S d.v.w
      0 < δ ∧ Regular T ∧ closure T ⊆ quietCore d.v (SI.light*Λ) ∧ frontier T = range F ∧
      Flat r.system F (Gross.phase x) ∧
      ∀ i, 0 < population r.input.state.signals T i ∧
        population r.input.state.signals T i = δ^3 * initial (core d.v.S d.v.w) i ∧
        M * population r.input.state.signals T i < amount x F (position i) (fun _ => 1) I := by
  have reg := regular_core d.v.dom.outer d.v.dom.co
  have pa : 0 < volume.real (core d.v.S d.v.w) := by
    have j : (core d.v.S d.v.w).Nonempty :=
      ⟨_,d.v.dom.nested d.wall.pressure.2.1⟩
    exact ENNReal.toReal_pos (d.v.dom.oo.measure_pos volume j).ne' reg.bd.measure_lt_top.ne
  have f : frontier (core d.v.S d.v.w) = range (torusMap d.v.S d.v.w) := by
    apply Subset.antisymm
    · exact component_frontier d.v.dom.outer.periodicTorus.isCompact_range_torusMap.isClosed _
    rintro _ ⟨q,rfl⟩
    rw [d.v.dom.oo.frontier_eq]
    refine ⟨?_,fun h => pathComponentIn_subset h (mem_range_self q)⟩
    have w := d.wall
    rw [← w.last,← w.outer,← Homeomorph.image_closure,CurvedFace.closure_core_eq _ w.ref.oo]
    exact ⟨_,Or.inr (mem_range_self q),rfl⟩
  exact tiny r d.v.dom.outer reg pa f rec.protected_core.positive hu M

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
