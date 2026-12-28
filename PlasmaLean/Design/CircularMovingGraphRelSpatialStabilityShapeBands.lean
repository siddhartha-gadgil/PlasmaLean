/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityShapes

/-! # Uniform geometric control on moving diagnostic annuli -/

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


/-- This condition is imposed on the spatial protocol before the
perturbed launch, independently of the measured kinetic solution. -/
def Survey.Sweeps (q : Survey v W B d D Λ) :=
  ∀ z ∈ Icc (0:ℝ) 1, Swept (scaledInner v (SI.light*Λ)) (scaledOuter v (SI.light*Λ))
    q.E (Dilation.back (SI.light*Λ) ⁻¹' B) (q.Z z)

theorem Survey.reswept (q : Survey v W B d D Λ) (pl : 1 ≤ SI.light*Λ)
    (b : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ q' : Survey v W B d D Λ, q'.Sweeps ∧ q'.E = q.E ∧ q'.k = q.k := by
  obtain ⟨Z,n,h⟩ := resweep q.tested.cuts (b.scale pl) (preimage_mono (subset_closure.trans ba))
  exact ⟨⟨q.E,Z,q.k,⟨n,q.tested.volume_eq,q.tested.lower,q.tested.upper,q.tested.wall⟩,
    q.grid,q.compact,q.inside,q.meas⟩,h,rfl,rfl⟩

/-- A shared coefficient for every occupied cut and annulus,
uniformly over scales and labels. -/
theorem swept_bands (b : Regular B) (ba : closure B ⊆ core v.R v.z) :
    ∃ C : ℝ, ∀ {Λ d D : ℝ} {W : Set Space} {q : Survey v W B d D Λ},
      1 ≤ SI.light*Λ → q.Sweeps → ∀ z ∈ Icc (0:ℝ) 1,
        Tube (pulled (SI.light*Λ) (q.Z z) ∩ core v.S v.w) C ∧
        Tube (pulled (SI.light*Λ) (q.band z) ∩ core v.S v.w) (C+C) := by
  obtain ⟨C,h⟩ := swept_tube (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co)
    b (subset_closure.trans ba) v.dom.nested
  refine ⟨C,?_⟩
  intro Λ d D W q pl a z hz
  have p := zero_lt_one.trans_le pl
  have u (r) (hr : r ∈ Icc (0:ℝ) 1) := h ((a r hr).pull p)
  have pr : 0 < resolution (SI.light*Λ) := Real.rpow_pos_of_pos p _
  have hi : min 1 (z+resolution (SI.light*Λ)) ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hz.1]),min_le_left _ _⟩
  have lo : max 0 (z-resolution (SI.light*Λ)) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [hz.2])⟩
  refine ⟨u z hz,?_⟩
  convert (u _ hi).diff (u _ lo) using 1
  ext w
  simp only [Survey.band,annulus,pulled,mem_inter_iff,mem_preimage,Set.mem_sdiff]
  tauto

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
