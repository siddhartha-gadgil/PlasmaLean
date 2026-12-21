/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularParallelPullback

/-! # Magnetic flux pulled back to field-line coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace PhaseData

variable {p : Poly}

def triple (B v w : Euclid3) : ℝ :=
  B 0*(v 1*w 2-v 2*w 1) + B 1*(v 2*w 0-v 0*w 2) + B 2*(v 0*w 1-v 1*w 0)

/-- Extend to a larger angle window to obtain a single launch neighbourhood. -/
theorem line_regular (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Ioo (-π) π, ContDiffAt ℝ n (linePosition g) (t,z) := by
  obtain ⟨G⟩ := flow_exists hh hp (T := 2*π) (by positivity)
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp π
  have incl : Icc (-π) π ⊆ Icc (-(2*π)) (2*π) :=
    Icc_subset_Icc (by linarith [pi_pos]) (by linarith [pi_pos])
  have agree : ∀ᶠ z in 𝓝 (0:Plane), EqOn (g.u z) (G.u z) (Icc (-π) π) := by
    filter_upwards [g.solution,G.solution,g.small hh hp r hr,G.small hh hp r hr] with z s b h j
    apply ODE_solution_unique_of_mem_Icc (v := speed p) (s := fun _ => Metric.closedBall 0 r)
      (K := K) (fun t ht => (reg t (Ioo_subset_Icc_self ht)).1)
      (show (0:ℝ) ∈ Ioo (-π) π from ⟨by linarith [pi_pos],pi_pos⟩)
      (fun t ht => (s.2 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (s.2 t (Ioo_subset_Icc_self ht)).1)
      (fun t ht => by simpa using (h t (Ioo_subset_Icc_self ht)).le)
      (fun t ht => (b.2 t (incl ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (b.2 t (incl (Ioo_subset_Icc_self ht))).1)
      (fun t ht => by simpa using (j t (incl (Ioo_subset_Icc_self ht))).le)
      (s.1.trans b.1.symm)
  let U := {x : ℝ × Plane | ContDiffAt ℝ n (fun y : ℝ × Plane => G.u y.2 y.1) x}
  have sub : Icc (-π) π ×ˢ {(0:Plane)} ⊆ interior U := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change z = 0 at hz
    subst z
    have jt := G.joint_smooth_on hh hp (t := t)
      ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩ n
    exact mem_interior_iff_mem_nhds.mpr (jt.eventually (by simp))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  filter_upwards [hv.mem_nhds (h2 (mem_singleton _)),eventually_eventually_nhds.mpr agree]
    with z hz eq t ht
  have sm : ContDiffAt ℝ n (fun y : ℝ × Plane => G.u y.2 y.1) (t,z) :=
    interior_subset (h3 ⟨h1 (Ioo_subset_Icc_self ht),hz⟩)
  have cj : ContDiffAt ℝ n (fun y : ℝ × Plane => g.u y.2 y.1) (t,z) := by
    apply sm.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually eq,
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)] with y hy hty
    exact hy (Ioo_subset_Icc_self hty)
  unfold linePosition position circle
  fun_prop

private theorem density_transport (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc (-π) π,
      ∃ L : Plane →L[ℝ] Plane, HasFDerivAt (fun y => g.u y t) L z ∧
        angular t (lineField g (t,z)) * L.det = weight p z := by
  filter_upwards [g.variation_at hh hp pi_pos.le,g.solution] with z var sol t ht
  obtain ⟨J,hj,hf,hd⟩ := var
  refine ⟨J t,hf t ht,?_⟩
  let d := fun s => Flow.density p s (g.u z s).1 (g.u z s).2
  let F := fun s => d s * (J s).det
  have der (s : ℝ) (hs : s ∈ Icc (-π) π) : HasDerivAt F 0 s := by
    obtain ⟨hu,hx,ha⟩ := sol.2 s hs
    have h := density_deriv hh hu hx (lt_trans (by norm_num) ha) (hd s hs).1
    exact FlowVariation.liouville (hd s hs).2 h
  have b := (convex_Icc (-π) π).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (der s hs).hasDerivWithinAt) (C := 0) (by simp)
    (show (0:ℝ) ∈ Icc (-π) π from ⟨by linarith [pi_pos],pi_pos.le⟩) ht
  rw [zero_mul] at b
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm b (norm_nonneg _)))
  have det : (ContinuousLinearMap.id ℝ Plane).det = 1 := LinearMap.det_id
  change d t * (J t).det = _
  simpa [det,F,d,sol.1,hj,weight] using eq

private theorem launch_vector {g : Flow p π} {t : ℝ} {z : Plane} {L : Plane →L[ℝ] Plane}
    (cp : DifferentiableAt ℝ (linePosition g) (t,z))
    (d : HasFDerivAt (fun y => g.u y t) L z) (v : Plane) :
    fderiv ℝ (linePosition g) (t,z) (0,v) = (L v).1 • circle t + (L v).2 • coordVec 2 := by
  have dz : HasDerivAt (fun s : ℝ => z+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have line : HasDerivAt (fun s : ℝ => (t,z+s • v)) (0,v) 0 :=
    (hasDerivAt_const _ _).prodMk dz
  have cp' : DifferentiableAt ℝ (linePosition g) (t,z+(0:ℝ) • v) := by simpa
  have d' : HasFDerivAt (fun y => g.u y t) L (z+(0:ℝ) • v) := by simpa
  have h := cp'.hasFDerivAt.comp_hasDerivAt 0 line
  have e := d'.comp_hasDerivAt 0 dz
  have dx : HasDerivAt (fun s : ℝ => (g.u (z+s • v) t).1) (L v).1 0 := e.fst
  have dy : HasDerivAt (fun s : ℝ => (g.u (z+s • v) t).2) (L v).2 0 := e.snd
  have k := ((dx.const_add 1).smul_const (circle t)).fun_add (dy.smul_const (coordVec 2))
  simpa only [zero_smul,add_zero] using h.unique k

private theorem triple_add (B v w : Euclid3) (a b : ℝ) :
    triple B (a • B+v) (b • B+w) = triple B v w := by
  simp only [triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem transverse (B : Euclid3) (t : ℝ) (L : Plane →L[ℝ] Plane) (v w : Plane) :
    triple B ((L v).1 • circle t + (L v).2 • coordVec 2)
      ((L w).1 • circle t + (L w).2 • coordVec 2) =
        -(angular t B * L.det) * (v.1*w.2-v.2*w.1) := by
  have dt : L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have e (x : Plane) : L x = x.1 • L (1,0) + x.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [dt,e v,e w]
  simp [triple,angular,circle,coordVec]
  ring

theorem line_flux (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Ioo (-π) π, ∀ v w : ℝ × Plane,
      triple (lineField g (t,z)) (fderiv ℝ (linePosition g) (t,z) v)
        (fderiv ℝ (linePosition g) (t,z) w) =
        labelFlux p z * (v.2.1*w.2.2 - v.2.2*w.2.1) := by
  filter_upwards [line_regular g hh hp 1,density_transport g hh hp,g.solution]
    with z reg tr sol t ht v w
  have cp := (reg t ht).differentiableAt (by simp)
  obtain ⟨L,d,flux⟩ := tr t (Ioo_subset_Icc_self ht)
  obtain ⟨dz,_,ha⟩ := sol.2 t (Ioo_subset_Icc_self ht)
  have pos : 0 < angular t (field p (t,g.u z t)) := lt_trans (by norm_num) ha
  let A := (1+(g.u z t).1)/angular t (field p (t,g.u z t))
  have eq (x : ℝ × Plane) : fderiv ℝ (linePosition g) (t,z) x =
      (x.1*A) • lineField g (t,z) +
        ((L x.2).1 • circle t + (L x.2).2 • coordVec 2) := by
    calc
      _ = fderiv ℝ (linePosition g) (t,z) (x.1 • ((1,0) : ℝ × Plane)+(0,x.2)) := by simp
      _ = _ := by
        rw [map_add,map_smul,linePosition_angle cp dz,arc_parallel pos,smul_smul,
          launch_vector cp d]
        rfl
  rw [eq v,eq w,triple_add,transverse,flux]
  rfl

end PhaseData
end PlasmaLean.Circular.Construction.Flow
