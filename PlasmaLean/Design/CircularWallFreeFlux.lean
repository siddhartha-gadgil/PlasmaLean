/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFreePath
public import PlasmaLean.Design.CircularWallVacuumTestChange
public import PlasmaLean.Design.CircularWallPlasmaTestChange
public import PlasmaLean.Design.CircularWallMovingIntegrable

/-! # Vacuum flux for motions preserving the wall as a set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open PhaseData

namespace CurvedFace

theorem vacuum_flux_free (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) {A c : ℝ → ℝ → ℝ} {V U : Set Space}
    (shell : WallShell i.toClockFace V A c) {Y F : Space → Space} (vac : VacuumField U Y)
    (sub : closure (core A c) \ core i.R i.z ⊆ U)
    (no : NoThrough (closure (core A c) \ core i.R i.z) (closure (core A c) \ core i.R i.z) Y)
    {Φ : ℝ → Space ≃ₜ Space} {b v : ShellL2 (closure (core A c) \ core i.R i.z)}
    (rate : ⇑b =ᵐ[volume.restrict (closure (core A c) \ core i.R i.z)] referenceRate Φ Y)
    (proj : ShellProjection (closure (core A c) \ core i.R i.z) b v)
    (test : ClosedTest (closure (core A c) \ core i.R i.z) F) (h : SmoothPath Φ)
    (fix : ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' range (torusMap A c) = range (torusMap A c)) :
    (∫ x in closure (core A c) \ core i.R i.z, inner ℝ (v x) (F x)) =
      i.surfaceRate Φ (fun x => inner ℝ (Y x) (F x)) := by
  let D := closure (core A c) \ core i.R i.z
  have cp : IsCompact D := i.compact_shell shell
  have cl := cp.isClosed.closure_eq
  have lim := h.vacuum_test_change cp vac sub rate proj test
  have ident := plasma_test_identity h cp.measurableSet cp.closure vac (by rwa [cl])
    (F := F) (by rwa [cl]) (by rwa [cl])
  obtain ⟨O,op,inc,cf,_⟩ := test
  have cover : D ⊆ U ∩ O := subset_inter sub inc
  have near : range i.toTestFace.map ⊆ D := by
    intro x hx
    have m : x ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq out]
      exact Or.inr hx
    exact ⟨subset_closure (shell.nested m), fun e => Set.disjoint_left.mp i.core_off e hx⟩
  let P := fun x => inner ℝ (Y x) (F x)
  have cont : ContinuousOn P (U ∩ O) :=
    (vac.contDiffOn.continuousOn.mono inter_subset_left).inner (𝕜 := ℝ)
      (cf.continuousOn.mono inter_subset_right)
  obtain ⟨idp,iep⟩ := moving_integrable h cp.closure (vac.isOpen.inter op) (by rwa [cl]) cont
  obtain ⟨w,l,chg⟩ := i.face_sweep h out axis (vac.isOpen.inter op) (near.trans cover) cont
  refine tendsto_nhds_unique (lim.congr' ?_) l
  have opA : IsOpen (core A c) := by
    obtain ⟨e,_,_,eq,_⟩ := shell.ambient
    rw [← eq]
    exact e.isOpenMap _ (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  filter_upwards [ident,iep,chg,wall_core h opA fix] with s es int diff hs
  have inside : core i.R i.z ⊆ closure (core A c) :=
    subset_closure.trans (shell.nested.trans subset_closure)
  have moved : Φ s '' core i.R i.z ⊆ closure (core A c) := by
    have eq : Φ s '' closure (core A c) = closure (core A c) := by
      rw [(Φ s).image_closure,hs]
    exact (image_mono inside).trans eq.subset
  obtain ⟨gain,loss⟩ := complement_gain_loss inside moved diff.1.1 diff.1.2
  have ed : Φ s '' D = closure (core A c) \ Φ s '' core i.R i.z :=
    fixed_wall_of_core _ hs _
  rw [← ed] at gain loss
  have integral := integral_gain_loss (cp.image (Φ s).continuous).measurableSet cp.measurableSet
    loss gain int idp
  rw [es]
  exact congrArg (fun a : ℝ => a/s) integral

end CurvedFace
end Persist

end PlasmaLean.Circular.Construction.Flow
