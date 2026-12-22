/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Uniform neighborhoods over a periodic face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


theorem uniform_face {E : Type*} [NormedAddCommGroup E] (G : Plane → E → Prop)
    (per : ∀ p : Plane, (p = (2*π,0) ∨ p = (0,2*π)) → ∀ q x, G (q+p) x ↔ G q x)
    (localG : ∀ q, ∀ᶠ y : Plane × E in 𝓝 (q,0), G y.1 y.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q x, ‖x‖ < δ → G q x := by
  let S := {p : Plane × E | G p.1 p.2}
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have sub : angularCell ×ˢ ({0} : Set E) ⊆ interior S := by
    rintro ⟨q,x⟩ ⟨_,hx⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (localG q)
  obtain ⟨U,V,_,ov,hu,hv,inc⟩ :=
    generalized_tube_lemma cp isCompact_singleton isOpen_interior sub
  obtain ⟨δ,pd,bd⟩ := Metric.mem_nhds_iff.mp (ov.mem_nhds (hv (mem_singleton _)))
  refine ⟨δ,pd,?_⟩
  intro q x hx
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π),q.2 - n • (2*π))
  have hp : p ∈ angularCell := ⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩
  have eq : q = p+(2*π*m,2*π*n) := by ext <;> simp [p,zsmul_eq_mul,mul_comm]
  have shift := periodic_add_int (f := fun a => G a x)
    (fun a => propext (per _ (Or.inl rfl) a x)) (fun a => propext (per _ (Or.inr rfl) a x)) p m n
  have vx : x ∈ V := bd (by simpa [Metric.mem_ball] using hx)
  rw [eq]
  exact shift.mpr (interior_subset (inc (show (p,x) ∈ U ×ˢ V from ⟨hu hp,vx⟩)))

end Persist

end PlasmaLean.Circular.Construction.Flow
