/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumPressure
public import PlasmaLean.Design.CircularWallTraceTangent

/-! # Two oriented boundary faces of the vacuum shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open scoped RealInnerProductSpace ContDiff
open PhaseData

theorem sheet_shell {U : Set Space} {S w : ℝ → ℝ → ℝ} {L β : ℝ}
    (out : i.Outward (core i.R i.z)) (shell : WallShell i.toClockFace U S w)
    (emb : EmbeddedTorus S w) (an : AnalyticOnNhd ℝ (torusMap S w) univ)
    (tor : FieldTorus (L • i.Y) S w β) :
    ∃ s : CurvedFace, s.R = S ∧ s.z = w ∧ s.Outward (core s.R s.z) ∧
      IsCompact (closure (core i.R i.z)) ∧ IsCompact (closure (core s.R s.z)) ∧
      circle 0 ∈ core i.R i.z ∧ closure (core i.R i.z) ⊆ core s.R s.z ∧
      closure (core s.R s.z) \ core i.R i.z ⊆ U ∧
      range i.toTestFace.map ⊆ U ∧ range s.toTestFace.map ⊆ U ∧
      TangentTrace i.R i.z (L • i.Y) ∧ TangentTrace s.R s.z (L • i.Y) := by
  have ne : (core i.R i.z).Nonempty := by
    obtain ⟨d,pd,go⟩ := out
    exact ⟨_,(go _ ⟨half_pos pd,half_lt_self pd⟩ 0).1⟩
  have ax : circle 0 ∈ core i.R i.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  have inc : core i.R i.z ⊆ core S w := subset_closure.trans shell.nested
  obtain ⟨s,rfl,rfl,os⟩ := enclosing_face emb an (ne.mono inc) shell.compact
  have cp := shell.compact.of_isClosed_subset isClosed_closure (closure_mono inc)
  refine ⟨s,rfl,rfl,os,cp,shell.compact,ax,shell.nested,shell.shell,?_,?_,?_,field_tangent tor emb⟩
  · intro x hx
    have h : x ∈ closure (core i.R i.z) := by rw [i.closure_core_eq out]; exact Or.inr hx
    exact shell.shell ⟨subset_closure (shell.nested h),fun m => pathComponentIn_subset m hx⟩
  · intro x hx
    have h : x ∈ closure (core s.R s.z) := by rw [s.closure_core_eq os]; exact Or.inr hx
    exact shell.shell ⟨h,fun m => pathComponentIn_subset (inc m) hx⟩
  · intro q
    refine ⟨L • (i.speed q • (i.ω,1)),?_⟩
    rw [map_smul]
    exact congrArg (L • ·) (i.vel q)

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
