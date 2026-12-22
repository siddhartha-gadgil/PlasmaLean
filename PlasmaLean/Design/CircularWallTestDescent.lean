/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMatchedSeams

/-! # Local descent of a periodic test across every seam -/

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

theorem MatchedSeams.descend {P : BoxPoint → Space} (m : MatchedSeams P)
    (cp : ∀ p ∈ cutBox 1, ContDiffAt ℝ 1 P p)
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv P p ≠ 0)
    {u : BoxPoint → ℝ} (ang : Angles u) (cu : ∀ p ∈ cutBox 1, ContDiffAt ℝ 1 u p) :
    ∃ f : Space → ℝ, (∀ p ∈ cutBox 1, f (P p) = u p) ∧
      ∀ x ∈ P '' cutBox 1, ∃ g : Space → ℝ, ContDiffAt ℝ 1 g x ∧
        ∀ᶠ y in 𝓝[P '' cutBox 1] x, g y = f y := by
  classical
  let f := fun x => u (Function.invFunOn P (cutBox 1) x)
  have val (p) (hp : p ∈ cutBox 1) : f (P p) = u p := by
    have mem : P p ∈ P '' cutBox 1 := mem_image_of_mem P hp
    obtain ⟨v,e,_,hv⟩ := m u ang p hp _ (Function.invFunOn_mem mem)
      (Function.invFunOn_eq mem).symm
    unfold f
    rw [e,hv]
  refine ⟨f,val,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨D,cd,left⟩ := chart_inverse (cp p hp) (nz p hp)
  let g := u ∘ D
  refine ⟨g,(show ContDiffAt ℝ 1 u (D (P p)) by rw [left.self_of_nhds]; exact cu p hp).comp _ cd,?_⟩
  let S := interior {x | g (P x) = u x}
  have good (q) (hq : q ∈ cutBox 1) (e : P q = P p) : q ∈ S := by
    obtain ⟨v,rfl,per,uv⟩ := m u ang p hp q hq e.symm
    apply mem_interior_iff_mem_nhds.mpr
    have c : Tendsto (fun x => x-v) (𝓝 (p+v)) (𝓝 p) := by
      simpa using (show Continuous (fun x : BoxPoint => x-v) by fun_prop).tendsto (p+v)
    filter_upwards [c.eventually left] with x hx
    change u (D (P x)) = u x
    rw [← per.sub_eq x,hx,uv.sub_eq]
  have cont : ContinuousOn P (cutBox 1) := fun x hx => (cp x hx).continuousAt.continuousWithinAt
  have closed := ((compact_cutBox 1).diff (show IsOpen S from isOpen_interior)).image_of_continuousOn
    (cont.mono sdiff_subset)
  have off : P p ∉ P '' (cutBox 1 \ S) := by
    rintro ⟨q,⟨hq,no⟩,e⟩
    exact no (good q hq e)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (closed.isClosed.isOpen_compl.mem_nhds off),
    self_mem_nhdsWithin] with y hy h
  obtain ⟨q,hq,rfl⟩ := h
  rw [val q hq]
  exact interior_subset (show q ∈ S from by
    by_contra no
    exact hy ⟨q,⟨hq,no⟩,rfl⟩)

end Persist

end PlasmaLean.Circular.Construction.Flow
