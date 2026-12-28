/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationShield
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMicroscopic

/-! # Exact locality on the scaled core, shell and exterior -/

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
theorem regions (start : d.LocalChange) (a : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    (c : b ∉ cthickening 13 (frontier (scaledOuter v Λ))) (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ w ∂volume.restrict (ball b 1),
      Operation.LocalPiece u x y (scaledInner v Λ) (scaledOuter v Λ) t w := by
  have j := shield wall pl a c
  have k : ball b 1 ⊆ ball b 12 := ball_subset_ball (by norm_num)
  have sub : scaledInner v Λ ⊆ scaledOuter v Λ := preimage_mono v.dom.nested
  by_cases i : b ∈ scaledInner v Λ
  · have si : ball b 12 ⊆ scaledInner v Λ := fun w hw => (same_side a w hw).mpr i
    have l := d.agreement start g ch sg pm (s₀.ref pair.inner le_rfl) (inventory x).continuous
      pair.start.le pair.inner.density (inner_start _ si) j t ht
    filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
    exact ⟨fun _ => h,fun _ n => (n (si (k hw))).elim,fun n => (n (sub (si (k hw)))).elim⟩
  have ni : Disjoint (ball b 12) (scaledInner v Λ) :=
    disjoint_left.mpr fun w hw r => i ((same_side a w hw).mp r)
  by_cases o : b ∈ scaledOuter v Λ
  · have so : ball b 12 ⊆ scaledOuter v Λ := fun w hw => (same_side c w hw).mpr o
    have l := d.agreement start g ch sg pm (s₀.ref pair.outer le_rfl) (inventory y).continuous
      pair.start.le pair.outer.density (middle_start _ ni so) j t ht
    filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
    exact ⟨fun m => (disjoint_left.mp ni (k hw) m).elim,fun _ _ => h,
      fun n => (n (so (k hw))).elim⟩
  have no : Disjoint (ball b 12) (scaledOuter v Λ) :=
    disjoint_left.mpr fun w hw r => o ((same_side c w hw).mp r)
  have r : ReferenceCell _ s P 10 L 0 0 := ReferenceCell.vacuum
    (n:=0) (Λ:=fun _ => Λ) (δ:=d.ε) (k:=d.k) (d.run 0)
  have l := d.agreement start g ch sg pm r continuous_const pair.start.le
    (fun _ _ _ => ⟨le_rfl,pair.start.le⟩) (vacuum_start ni no) j t ht
  filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
  exact ⟨fun m => (disjoint_left.mp ni (k hw) m).elim,
    fun m _ => (disjoint_left.mp no (k hw) m).elim,fun _ => h⟩

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
