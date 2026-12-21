/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellAmbient

/-! # Uniform tangency estimates for nearby parametrized surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open Metric

theorem tangent_move {R z : ℝ → ℝ → ℝ} {W : Space → Space} {V : Set Space} {ε : ℝ}
    (i : EmbeddedTorus R z) (op : IsOpen V) (sub : range (torusMap R z) ⊆ V)
    (cw : ContinuousOn W V) (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = W (torusMap R z q))
    (pe : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {Y : Plane → Space}, C1Move (torusMap R z) Y δ →
      ∀ q, ∃ v, ‖W (Y q) - fderiv ℝ Y q v‖ < ε := by
  let K := torusMap R z
  let J := fun q => (K q, fderiv ℝ K q)
  let S := {x : Space × (Plane →L[ℝ] Space) | ∃ v, ‖W x.1 - x.2 v‖ < ε}
  have c : ContDiff ℝ 2 K := i.toPeriodicC2Torus.contDiff_torusMap
  have cj : Continuous J := c.continuous.prodMk (c.continuous_fderiv (by norm_num))
  have per (v : Plane) (h : Function.Periodic K v) : Function.Periodic J v := by
    intro q
    unfold J
    rw [h q,← fderiv_comp_add_right,funext h]
  have cp : IsCompact (range J) := by
    have px := per (2*π,0) i.periodicTorus.torusMap_add_θ
    have py := per (0,2*π) i.periodicTorus.torusMap_add_φ
    have cover : range J = J '' (Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)) := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨q,rfl⟩
      obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
      obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
      rw [zero_add] at hm hn
      rw [← px.sub_zsmul_eq m,← py.sub_zsmul_eq n]
      apply mem_image_of_mem
      rw [mem_prod]
      simpa using And.intro (Ico_subset_Icc_self hm) (Ico_subset_Icc_self hn)
    rw [cover]
    exact (isCompact_Icc.prod isCompact_Icc).image cj
  have inc : range J ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨v,hv⟩ := tan q
    have wa : ContinuousAt W (K q) := cw.continuousAt (op.mem_nhds (sub (mem_range_self _)))
    have a : ContinuousAt (fun x : Space × (Plane →L[ℝ] Space) => ‖W x.1 - x.2 v‖) (J q) :=
      by
        have e : ContinuousAt (fun x : Space × (Plane →L[ℝ] Space) => W x.1) (J q) :=
          wa.comp (x := J q) (f := Prod.fst) continuousAt_fst
        have l : ContinuousAt (fun x : Space × (Plane →L[ℝ] Space) => x.2 v) (J q) := by fun_prop
        exact (e.sub l).norm
    apply mem_interior_iff_mem_nhds.mpr
    have near := a.eventually (gt_mem_nhds (show ‖W (J q).1 - (J q).2 v‖ < ε by
      simp [J,K,hv,pe]))
    exact near.mono fun _ h => ⟨v,h⟩
  obtain ⟨δ,pδ,small⟩ := cp.exists_cthickening_subset_open isOpen_interior inc
  refine ⟨δ,pδ,?_⟩
  intro Y h q
  apply interior_subset (small (a := (Y q,fderiv ℝ Y q)) ?_)
  apply closedBall_subset_cthickening (mem_range_self (f := J) q)
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm]
  exact h q

end PlasmaLean.Circular.Construction.Flow.Persist
