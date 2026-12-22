/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxShellEndpoints

/-! # Extending a periodic scalar test off an interface -/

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

open scoped Manifold

theorem CurvedFace.face_extension (i : CurvedFace) {u : Plane → ℝ} (c : ContDiff ℝ 2 u)
    (per : ∀ p q, i.toTestFace.map p = i.toTestFace.map q → u p = u q) :
    ∃ f : Space → ℝ, ContDiff ℝ 2 f ∧ ∀ q, f (i.toTestFace.map q) = u q := by
  let t := fun x : Space => {a : ℝ | ∀ q, i.toTestFace.map q = x → a = u q}
  have cv (x) : Convex ℝ (t x) := by
    intro a ha b hb r s _ _ e q hq
    rw [ha q hq,hb q hq,← add_smul,e,one_smul]
  obtain ⟨d,pd,sep⟩ := i.tube_separated
  have patch (x) : ∃ U ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiffOn ℝ 2 g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ range i.toTestFace.map
    · obtain ⟨q,rfl⟩ := hx
      obtain ⟨D,an,left,right,_⟩ := i.tube_inverse q
      have base : D (i.toTestFace.map q) = (0,q) := by
        simpa [tube,ray] using left.self_of_nhds
      have small : ∀ᶠ y in 𝓝 (i.toTestFace.map q), |(D y).1| < d :=
        an.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [base] using pd))
      let g := fun y => u (D y).2
      have cg : ContDiffAt ℝ 2 g (i.toTestFace.map q) :=
        c.contDiffAt.comp _ an.contDiffAt.snd
      have m : ∀ᶠ y in 𝓝 (i.toTestFace.map q), ContDiffAt ℝ 2 g y ∧ g y ∈ t y := by
        filter_upwards [cg.eventually (by simp),small,right] with y cy hy ey
        refine ⟨cy,?_⟩
        intro p hp
        apply per
        apply (sep (D y).1 0 hy (by simpa using pd) (D y).2 p ?_).2
        change i.tube (D y) = i.tube (0,p)
        rw [ey]
        simpa [tube,ray] using hp.symm
      exact ⟨_,m,g,fun y hy => hy.1.contDiffWithinAt,fun y hy => hy.2⟩
    · have cl : IsClosed (range i.toTestFace.map) :=
        i.emb.periodicTorus.isCompact_range_torusMap.isClosed
      exact ⟨_,cl.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,
        fun _ hy p hp => False.elim (hy ⟨p,hp⟩)⟩
  obtain ⟨f,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n := 2) cv
    (fun x => by
      obtain ⟨U,hu,g,reg,m⟩ := patch x
      exact ⟨U,hu,g,reg.contMDiffOn,m⟩)
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,fun q => h _ q rfl⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
