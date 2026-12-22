/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowTrack

/-! # A compact common tube for nearby launch trajectories -/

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
open Travel

theorem runs_local {W : Space → Space} {U V S : Set Space} {a : Plane} {y : ℝ → Plane}
    (path : Path W (2*π) a y) (vac : VacuumField U W) (ov : IsOpen V) (os : IsOpen S)
    (mu : ∀ t ∈ Icc (-(2*π)) (2*π), point (t,y t) ∈ U)
    (mv : ∀ t ∈ Icc (-(2*π)) (2*π), point (t,y t) ∈ V)
    (ms : ∀ t ∈ Icc (-(2*π)) (2*π), point (t,y t) ∈ S)
    (pos : ∀ t ∈ Icc (-(2*π)) (2*π), 0 < angular t (W (point (t,y t)))) :
    ∃ (K : Set Input) (D : Set Plane), IsCompact K ∧ MapsTo point K S ∧
      (∀ p ∈ K, 0 < angular p.1 (W (point p))) ∧ IsOpen D ∧ a ∈ D ∧
      ∀ᶠ B in fields W V, ∀ q : Input, |q.1| ≤ 2*π → q.2 ∈ D → RunsIn K V B q := by
  let I := Icc (-(2*π)) (2*π)
  let f := fun t => speedOf W t (y t)
  have d (t) (ht : t ∈ I) : HasDerivAt y (f t) t := (path.2 t ht).1
  have cv : ContinuousOn f I := by
    intro t ht
    exact ((path.2 t ht).2.continuousAt.comp (f := fun s => (s,y s))
      (continuousAt_id.prodMk (d t ht).continuousAt)).continuousWithinAt
  obtain ⟨Y,cY,eq,dY⟩ := extend_path two_pi_pos.le d cv
  have e0 : Y 0 = a := (eq (show (0:ℝ) ∈ I from ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩)).trans path.1
  have sy (t) (_ : t ∈ I) := cY.contDiffAt (x := t)
  have dy (t) (ht : t ∈ I) : HasDerivAt Y (speedOf W t (Y t)) t := by
    rw [eq ht]
    exact dY t ht
  have u (t) (ht : t ∈ I) : point (t,Y t) ∈ U := by rw [eq ht]; exact mu t ht
  have m (t) (ht : t ∈ I) : point (t,Y t) ∈ V := by rw [eq ht]; exact mv t ht
  have p (t) (ht : t ∈ I) : 0 < angular t (W (point (t,Y t))) := by rw [eq ht]; exact pos t ht
  let C := (fun t => (t,Y t)) '' I
  have cp : IsCompact C := isCompact_Icc.image (continuous_id.prodMk cY.continuous)
  let O := {q : Input | point q ∈ S ∧ 0 < angular q.1 (W (point q))}
  have sub : C ⊆ interior O := by
    rintro _ ⟨t,ht,rfl⟩
    have mt : point (t,Y t) ∈ S := by rw [eq ht]; exact ms t ht
    have cont : ContinuousAt (W ∘ point) (t,Y t) :=
      (vac.differentiableAt (u t ht)).continuousAt.comp point_smooth.continuous.continuousAt
    have comp (j : Fin 3) : ContinuousAt (fun q => W (point q) j) (t,Y t) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.continuousAt.comp cont
    have ca : ContinuousAt (fun q : Input => angular q.1 (W (point q))) (t,Y t) :=
      ((Real.continuous_sin.continuousAt.comp continuousAt_fst).neg.mul (comp 0)).add ((Real.continuous_cos.continuousAt.comp continuousAt_fst).mul (comp 1))
    exact mem_interior_iff_mem_nhds.mpr
      ((point_smooth.continuous.continuousAt.eventually (os.eventually_mem mt)).and
        (ca.eventually (lt_mem_nhds (p t ht))))
  obtain ⟨r,pr,ck⟩ := cp.exists_cthickening_subset_open isOpen_interior sub
  obtain ⟨near,s,ps,good⟩ := near_speed sy vac ov u m p fields_vac fields_val fields_der
  obtain ⟨X,tr⟩ := near.track two_pi_pos.le
  obtain ⟨δ,pδ,small⟩ := tr _ (lt_min pr ps)
  refine ⟨cthickening r C,ball a δ,cp.cthickening,fun _ h => (interior_subset (ck h)).1,
    fun _ h => (interior_subset (ck h)).2,isOpen_ball,mem_ball_self pδ,?_⟩
  filter_upwards [fields_vac,good,small] with B vb gb sb
  intro q hq dq
  let z := -Y 0 + q.2
  have lz : ‖z‖ < δ := by simpa [z,e0,mem_ball,dist_eq_norm,sub_eq_neg_add] using dq
  have tq := sb z lz
  let w := X B z
  let b := fun t => Y t + w t
  have b0 : b 0 = q.2 := by
    have e : w 0 = -Y 0 + q.2 := tq.1
    simp [b,e]
  have ok (t) (ht : t ∈ I) :
      HasDerivAt b (speedOf B t (b t)) t ∧ point (t,b t) ∈ V ∧
      0 < angular t (B (point (t,b t))) := by
    obtain ⟨da,ha⟩ := tq.2 t ht
    refine ⟨?_,gb t ht (w t) (by simpa [w] using (lt_min_iff.mp ha).2.le)⟩
    simpa [shifted,b,w,Pi.add_def] using (dy t ht).add da
  have path' : Path B (2*π) q.2 b := travel_path vb b0 ok
  refine ⟨hq,⟨b,b0,path'.back_eq two_pi_pos.le,ok⟩,?_⟩
  intro t ht
  have hh : t ∈ I := by
    have l : dist t 0 ≤ dist (0:ℝ) q.1 := Real.dist_le_of_mem_uIcc ht left_mem_uIcc
    rw [Real.dist_eq,Real.dist_eq,sub_zero,zero_sub,abs_neg] at l
    exact abs_le.mp (l.trans hq)
  rw [track_eq path' hh]
  refine mem_cthickening_of_dist_le _ (t,Y t) _ _ ⟨t,hh,rfl⟩ ?_
  rw [Prod.dist_eq,dist_self,max_le_iff,dist_eq_norm]
  exact ⟨pr.le,by simpa [b,w] using (lt_min_iff.mp (tq.2 t hh).2).1.le⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
