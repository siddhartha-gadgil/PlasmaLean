/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDomains

/-! # Extension of the movement estimate from a period square -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PhaseData

variable {R z S w : ℝ → ℝ → ℝ}

theorem move_box {δ : ℝ} (i : EmbeddedTorus R z) (o : EmbeddedTorus S w)
    (h : ∀ q ∈ Icc (-π) π ×ˢ Icc (-π) π, ‖torusMap S w q - torusMap R z q‖ ≤ δ ∧
      ‖fderiv ℝ (torusMap S w) q - fderiv ℝ (torusMap R z) q‖ ≤ δ) :
    C1Move (torusMap R z) (torusMap S w) δ := by
  let P := fun q => ‖torusMap S w q - torusMap R z q‖ ≤ δ ∧
    ‖fderiv ℝ (torusMap S w) q - fderiv ℝ (torusMap R z) q‖ ≤ δ
  have shift (v : Plane) (p : Function.Periodic (torusMap R z) v)
      (u : Function.Periodic (torusMap S w) v) : Function.Periodic P v := by
    intro q
    unfold P
    rw [p q,u q,← fderiv_comp_add_right,funext u,← fderiv_comp_add_right,funext p]
  have px := shift (2*π,0) i.periodicTorus.torusMap_add_θ o.periodicTorus.torusMap_add_θ
  have py := shift (0,2*π) i.periodicTorus.torusMap_add_φ o.periodicTorus.torusMap_add_φ
  intro q
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 (-π)
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 (-π)
  rw [show -π+2*π = π by ring] at hm hn
  change P q
  rw [← px.sub_zsmul_eq m,← py.sub_zsmul_eq n]
  apply h
  rw [mem_prod]
  simpa using And.intro (Ico_subset_Icc_self hm) (Ico_subset_Icc_self hn)

end PlasmaLean.Circular.Construction.Flow.Persist
