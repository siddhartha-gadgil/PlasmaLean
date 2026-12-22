/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphEnergy
public import PlasmaLean.Design.CircularWallBulkShell

/-! # An ambient motion stays in a normal tube for small times -/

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

theorem CurvedFace.tube_cover (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space}
    (h : SmoothPath Φ) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ s in 𝓝 (0:ℝ), Φ s '' range i.toTestFace.map ⊆ i.tube '' {p | |p.1| < δ} := by
  let V := i.tube '' {p | |p.1| < δ}
  have sub : range i.toTestFace.map ⊆ interior V := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
    have e : D (i.toTestFace.map q) = (0,q) := by
      simpa [tube,ray] using left.self_of_nhds
    have near : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < δ :=
      an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [e] using pd))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near,right] with y hy ey
    exact ⟨D y,hy,ey⟩
  have cp : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨u,v,ou,_,su,sv,inc⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) cp ((isOpen_interior (s := V)).preimage h.forward.continuous)
    (by rintro ⟨s,x⟩ ⟨hs,hx⟩
        change Φ s x ∈ interior V
        rw [show s = 0 from hs,h.start]
        exact sub hx)
  filter_upwards [ou.mem_nhds (su (mem_singleton 0))] with s hs
  rintro _ ⟨x,hx,rfl⟩
  exact interior_subset (inc (a := (s,x)) ⟨hs,sv hx⟩)

end Persist

end PlasmaLean.Circular.Construction.Flow
