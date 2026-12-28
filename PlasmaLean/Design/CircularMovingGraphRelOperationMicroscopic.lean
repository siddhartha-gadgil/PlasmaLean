/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationRegions

/-! # Spatial locality of all complete pulses at each fixed dilation -/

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


namespace CompleteRun

variable {pt : (0:ℝ) ≤ 10} (d : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (g : Every.Traces a.p P masses (charges e) rate 10 L (Λ*R+10) (P.A+10*N)
      d.g (d.run 0).w (d.run 0).u₀ (H ∘ Dilation.back Λ) d.J u)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N) (s₀ : Settings s P M P' L c) (pair : Column.Shared x y M P')

include g wall ch sg pl pm s₀ pair in
theorem microscopic_local (start : d.LocalChange)
    (initial : ∀ᵐ z ∂volume, Perturb.InitialPiece (u 0 z) x y
      (scaledInner v Λ) (scaledOuter v Λ) z) : Operation.Local u x y (scaledInner v Λ) (scaledOuter v Λ) 13 := by
  have cl (t : ℝ) (ht : t ∈ Icc 0 10) : ∀ᵐ w ∂volume,
      w ∉ cthickening 13 (frontier (scaledInner v Λ)) →
      w ∉ cthickening 13 (frontier (scaledOuter v Λ)) →
      Operation.LocalPiece u x y (scaledInner v Λ) (scaledOuter v Λ) t w := by
    let D := {b : Space | b ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
      b ∉ cthickening 13 (frontier (scaledOuter v Λ))}
    have h := patch_cover (D:=D)
      (q:=Operation.LocalPiece u x y (scaledInner v Λ) (scaledOuter v Λ) t)
      (fun _ m => d.regions g wall ch sg pl pm s₀ pair start m.1 m.2 t ht)
    exact h.mono fun _ e a c => e ⟨a,c⟩
  refine ⟨initial,?_,cl⟩
  intro t ht
  filter_upwards [cl t ht] with w e h
  exact (e (far_frontier (preimage_mono v.dom.nested) h) (far_frontier (Subset.refl _) h)).outside
    fun m => h (self_subset_cthickening _ m)

end CompleteRun

/-- The local reference test follows for every positive dilation admitting
a complete run, with no new lower threshold on the size. -/
theorem microscopic (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e : ℝ) :
    Microscopic v H x y e := by
  intro P P₀ R N Q pair hc hq _ _ _ hn hQ pN α pos L ql F fl hi
  have s₀ : Settings (Sensors.radial _ pN F hi) P P.A P₀ L c :=
    ⟨hc,hq,hQ.trans ql.le,le_add_of_nonneg_right (mul_nonneg (by norm_num) hn),le_rfl,rfl,
      fun z hz => Transfer.Window.outer_plateau _ pN F z
        ((mem_closedBall_zero_iff.mp hz).trans fl)⟩
  have sg := (cube_rates pos rfl L).2.2
  refine Eventually.of_forall fun _ pl r _ g =>
    r.microscopic_local g wall ch sg pl pN s₀ pair r.unchanged ?_
  filter_upwards [r.initial_piece g] with z hz
  exact ⟨fun h => by rw [hz.first h]; exact Perturb.Same.refl _,
    fun h j => by rw [hz.second h j]; exact Perturb.Same.refl _,hz.outside⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
