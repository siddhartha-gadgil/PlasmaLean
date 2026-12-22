/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphShellEndpoints

/-! # Radial description of the interior of the enclosing magnetic wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
namespace CurvedFace
variable (i : CurvedFace)

theorem radial_wall {d : ℝ} (pd : 0 < d) (sep : i.UniqueBand d)
    (side : ∀ q, i.tube (-d,q) ∈ core i.R i.z ∧ i.tube (d,q) ∉ closure (core i.R i.z))
    {V : Set Space} (inc : V ⊆ i.strip d)
    {R z : ℝ → ℝ → ℝ} (wall : WallShell i.toClockFace V R z)
    {b : Label} (hb : Height b d)
    (graph : range (torusMap R z) = range (fun q => i.tube (b q,q)))
    (q : Plane) {r : ℝ} (hr : |r| < d) (ne : r ≠ b q) :
    i.tube (r,q) ∈ core R z ↔ r < b q := by
  obtain ⟨Φ,_,eq,im,_⟩ := wall.ambient
  have small (p) : |b p| < d := by rw [abs_of_pos (hb.small p).1]; exact (hb.small p).2
  have away (x) (hx : x ∉ i.strip d) : x ∈ Φ '' core i.R i.z ↔ x ∈ core i.R i.z := by
    rw [im]
    exact ⟨fun h => by
      by_contra nope
      exact hx (inc (wall.shell ⟨subset_closure h,nope⟩)),
      fun h => wall.nested (subset_closure h)⟩
  rw [← im]
  exact radial_membership pd sep (i.descends hb.px hb.py) small (eq.trans graph) away q
    (side q).1 (fun h => (side q).2 (subset_closure h)) hr ne

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
