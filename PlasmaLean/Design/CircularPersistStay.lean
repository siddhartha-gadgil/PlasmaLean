/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTrial

/-! # Uniform containment of nearby trial curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

open Metric

theorem stay {H I : ℝ → ℝ} {S : Set Plane} (op : IsOpen S)
    (per : Function.Periodic (fun y => y ∈ S) ((2*π,0):Plane))
    (a : Continuous (fun t => (H t,I t)))
    (deg : ∀ t, (H (t+2*π),I (t+2*π)) = (H t,I t) + ((2*π,0):Plane))
    (ins : ∀ t, (H t,I t) ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {P Y q Ω γ M w d e}, 0 < w → d ≤ δ →
      Trial P Y q H I Ω γ M w d e → ∀ t : ℝ, ((Y t).1.re,(Y t).2.re) ∈ S := by
  let F := fun (t d _ : ℝ) => closedBall (H t,I t) d ⊆ S
  have pp (d M : ℝ) : Function.Periodic (fun t => F t d M) (2*π) := by
    intro t
    simp only [F,deg]
    let v := ((2*π,0):Plane)
    apply propext
    constructor
    · intro h z hz
      exact (per z).mp (h (show z+v ∈ _ by simpa only [v,mem_closedBall,dist_add_right] using hz))
    · intro h z hz
      have mem : z-v ∈ closedBall (H t,I t) d := by
        rw [mem_closedBall,← dist_add_right _ _ v,sub_add_cancel]
        exact hz
      simpa only [v,sub_add_cancel] using (per (z-v)).mpr (h mem)
  have loc (t : ℝ) : ∃ d M, 0 < d ∧ ∀ᶠ u in 𝓝 t, F u d M := by
    obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (ins t))
    refine ⟨r/2,0,half_pos pr,?_⟩
    filter_upwards [a.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds (H t,I t) (half_pos pr))] with u hu
    intro z hz
    apply sub
    exact (dist_triangle z (H u,I u) (H t,I t)).trans
      ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hu)).trans (by rw [add_halves]))
  obtain ⟨δ,_,pd,bd⟩ := RotationSeries.periodic_bound F pp
    (fun _ _ _ _ _ h _ hd _ => (closedBall_subset_closedBall hd).trans h) loc
  refine ⟨δ,pd,?_⟩
  intro P Y q Ω γ M w d e pw hd tr t
  apply bd t
  have c := ((tr.near pw).1 t).trans hd
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  simpa [Real.dist_eq,embedPoint] using And.intro
    ((Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans c))
    ((Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans c))

end PlasmaLean.Circular.Construction.Flow.Persist
