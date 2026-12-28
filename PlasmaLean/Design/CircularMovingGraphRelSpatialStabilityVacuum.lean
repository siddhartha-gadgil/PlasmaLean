/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityProtected

/-! # Finite propagation of all neutral launches into the exterior -/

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

open CompleteRun Cuts

variable (g : Traced r u)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    (pm : 0 ≤ P.A+10*N)

include g wall ch sg pl pm in
/-- The exterior vacuum survives without a prescribed collar or parity.
Relative perturbations leave every empty launch cell exactly empty. -/
theorem vacuum (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z, z ∉ cthickening 13 (scaledOuter v Λ) → u t z = 0 := by
  apply patch_cover (D:=(cthickening 13 (scaledOuter v Λ))ᶜ) (q:=fun z => u t z = 0)
  intro b h
  have f := far_frontier (preimage_mono v.dom.nested) h
  have a := far_frontier (Subset.refl _) h
  have out : b ∉ scaledOuter v Λ := fun m => h (self_subset_cthickening _ m)
  have no : Disjoint (ball b 12) (scaledOuter v Λ) :=
    disjoint_left.mpr fun w hw m => out ((same_side a w hw).mp m)
  have ni := no.mono_right (show scaledInner v Λ ⊆ scaledOuter v Λ from preimage_mono v.dom.nested)
  have fix : Protected r b := by
    intro n
    filter_upwards [(r.run n).relative.vacant,(r.run n).nominal.2.1] with z j k hz
    have l := k.2.2 (fun m => disjoint_left.mp no hz m)
    exact (j l).trans l.symm
  have ref : ReferenceCell _ s P 10 L 0 0 := ReferenceCell.vacuum
    (n:=0) (Λ:=fun _ => Λ) (δ:=r.ε) (k:=r.k) (r.run 0)
  exact fix.agreement g ch sg pm ref continuous_const (M:=0) le_rfl
    (fun _ _ _ => ⟨le_rfl,le_rfl⟩) (vacuum_start ni no) (shield wall pl f a) t ht

include g wall ch sg pl pm in
theorem vacant {s' : SI.System O} (th : Spatial.Thermal s' a.p P u) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z, z ∉ cthickening (SI.light*13) (scaledOuter v (SI.light*Λ)) → s'.Vacant t z := by
  have q : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  rw [show scaledOuter v (SI.light*Λ) = Dilation.back SI.light ⁻¹' scaledOuter v Λ from
    (scale_preimage _ _).symm,Operation.closed_scale Spatial.light_pos]
  filter_upwards [q.ae (vacuum g wall ch sg pl pm t ht)] with z j h
  exact Operation.vacant th (j h)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
