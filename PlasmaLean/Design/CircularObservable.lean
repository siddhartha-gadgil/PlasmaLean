/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFlow

/-! # Field strength and arclength along nonlinear trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter
open scoped Topology

namespace Flow

variable {p : Poly} {T : ℝ} (g : Flow p T)

def ray (x y e t : ℝ) := g.u (e • (x,y)) t

def field (p : Poly) (w : ℝ × Plane) :=
  target p (position w.1 w.2.1 w.2.2)

def arc (p : Poly) (w : ℝ × Plane) :=
  (1+w.2.1) • tangent w.1 + (speed p w.1 w.2).1 • circle w.1 +
    (speed p w.1 w.2).2 • coordVec 2

def strength (x y e t : ℝ) := ‖field p (t,g.ray x y e t)‖
def length (x y e t : ℝ) := ‖arc p (t,g.ray x y e t)‖

theorem ray_zero (x y t : ℝ) (ht : t ∈ Icc (-T) T) : g.ray x y 0 t = 0 := by
  simp only [ray,zero_smul,g.zero t ht]

theorem base (hp : Seed.Fits p) (x y t : ℝ) (ht : t ∈ Icc (-T) T) :
    g.strength x y 0 t = 2-cos t ∧ g.length x y 0 t = 1 := by
  have ht' : ‖tangent t‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
  have ht1 : ‖tangent t‖ = 1 := by nlinarith [norm_nonneg (tangent t)]
  simp [strength,length,field,arc,g.ray_zero x y t ht,position,speed,velocity_zero hp,
    axis_strength hp,ht1]

theorem variations (hh : IsHarmonic p) (hp : Seed.Fits p) (x y t : ℝ)
    (ht : t ∈ Icc (-T) T) :
    HasDerivAt (fun e => g.strength x y e t) (-(2-cos t)*Linear.R x y t) 0 ∧
    HasDerivAt (fun e => g.length x y e t) (Linear.R x y t) 0 := by
  have h : HasDerivAt (fun e => g.ray x y e t) (displacement x y t) 0 := g.launch x y t ht
  have c : DifferentiableAt ℝ (fun e => speed p t (g.ray x y e t)) 0 := by
    have d : DifferentiableAt ℝ (Function.uncurry (speed p)) (t,g.ray x y 0 t) := by
      rw [g.ray_zero x y t ht]
      exact (g.smooth t ht).differentiableAt one_ne_zero
    exact d.comp (𝕜 := ℝ) (f := fun e => (t,g.ray x y e t)) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk h).differentiableAt
  exact cylindrical_variations hh hp t (R := fun e => 1+(g.ray x y e t).1)
    (Z := fun e => (g.ray x y e t).2) (U := fun e => (speed p t (g.ray x y e t)).1)
    (V := fun e => (speed p t (g.ray x y e t)).2)
    (by simp [g.ray_zero x y t ht]) (by simp [g.ray_zero x y t ht])
    (by simp [g.ray_zero x y t ht,speed,velocity_zero hp])
    (by simp [g.ray_zero x y t ht,speed,velocity_zero hp])
    (h.fst.const_add 1) h.snd c.fst.hasDerivAt c.snd.hasDerivAt

theorem observable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hh : IsHarmonic p) (hp : Seed.Fits p) (x y : ℝ) (F : ℝ × Plane → E)
    (hf : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 F (t,0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e : ℝ in 𝓝 0,
      ContinuousOn (fun t => ‖F (t,g.ray x y e t)‖) (Icc (-T) T) ∧
      ∀ t ∈ Icc (-T) T, |‖F (t,g.ray x y e t)‖ - ‖F (t,g.ray x y 0 t)‖| ≤ K * |e| := by
  let S := Icc (-T) T
  let W := {w | ContDiffAt ℝ 1 F w}
  have sub : S ×ˢ ({0} : Set Plane) ⊆ interior W := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change z = 0 at hz
    subst z
    exact mem_interior_iff_mem_nhds.mpr ((hf t ht).eventually (by simp))
  obtain ⟨U,V,_,ho,hU,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior sub
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hV (mem_singleton _)))
  have hv : ContDiffOn ℝ 1 F (S ×ˢ Metric.closedBall (0 : Plane) r) :=
    fun _ hw => (show ContDiffAt ℝ 1 F _ from
      interior_subset (hUV ⟨hU hw.1,hball hw.2⟩)).contDiffWithinAt
  obtain ⟨K,hK⟩ := hv.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  have cr : Continuous (displacement x y) := continuous_iff_continuousAt.mpr
    (fun t => (linearized hh hp x y t).continuousAt)
  obtain ⟨M,hM⟩ := (show IsCompact S from isCompact_Icc).exists_bound_of_continuousOn cr.continuousOn
  let A := 1+|M|
  have ha : 0 < A := by unfold A; positivity
  refine ⟨K*A,by positivity,?_⟩
  have lim : Tendsto (fun e : ℝ => e • (x,y)) (𝓝 0) (𝓝 (0 : Plane)) := by
    have c : Continuous (fun e : ℝ => e • (x,y)) := by fun_prop
    simpa only [zero_smul] using c.tendsto 0
  filter_upwards [lim.eventually g.solution,g.estimate x y 1 one_pos,
    Metric.ball_mem_nhds (0 : ℝ) (div_pos hr ha)] with e hs he small
  have bd (t : ℝ) (ht : t ∈ S) : ‖g.ray x y e t‖ ≤ A*|e| := by
    apply (norm_le_norm_sub_add _ (e • displacement x y t)).trans
    apply (add_le_add_left (he t ht) _).trans
    rw [norm_smul,Real.norm_eq_abs]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_left ((hM t ht).trans (le_abs_self M)) (abs_nonneg e)]
  have mem (t : ℝ) (ht : t ∈ S) : g.ray x y e t ∈ Metric.closedBall (0 : Plane) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,lt_div_iff₀ ha,mul_comm] at small
    exact (bd t ht).trans small.le
  constructor
  · have cu : ContinuousOn (g.ray x y e) S :=
      fun t ht => (hs.2 t ht).1.continuousAt.continuousWithinAt
    exact (hv.continuousOn.comp (continuousOn_id.prodMk cu) (fun t ht => ⟨ht,mem t ht⟩)).norm
  · intro t ht
    rw [g.ray_zero x y t ht]
    have b := hK.norm_sub_le (x := (t,g.ray x y e t)) (y := (t,0)) ⟨ht,mem t ht⟩
      ⟨ht,Metric.mem_closedBall_self hr.le⟩
    rw [← dist_eq_norm (t,g.ray x y e t),Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_zero_right] at b
    exact (abs_norm_sub_norm_le _ _).trans (b.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bd t ht) K.coe_nonneg))

theorem field_smooth (hh : IsHarmonic p) (t : ℝ) :
    ContDiffAt ℝ 1 (field p) (t,0) := by
  have h : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  let chart := fun w : ℝ × Plane => position w.1 w.2.1 w.2.2
  have hc : chart (t,0) ∈ domain := by simpa [chart,position] using circle_mem t
  exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hc)).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (t,0)
      (show ContDiffAt ℝ 1 chart (t,0) by unfold chart position circle; fun_prop)

theorem regular (hh : IsHarmonic p) (hp : Seed.Fits p) (x y : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ e : ℝ in 𝓝 0,
      ContinuousOn (g.strength x y e) (Icc (-T) T) ∧
      ContinuousOn (g.length x y e) (Icc (-T) T) ∧
      ∀ t ∈ Icc (-T) T, |g.strength x y e t - g.strength x y 0 t| ≤ K * |e| ∧
        |g.length x y e t - g.length x y 0 t| ≤ K * |e| := by
  obtain ⟨A,ha,fa⟩ := g.observable hh hp x y (field p) (fun t _ => field_smooth hh t)
  have smooth (t : ℝ) (ht : t ∈ Icc (-T) T) : ContDiffAt ℝ 1 (arc p) (t,0) := by
    have h := g.smooth t ht
    unfold arc tangent circle
    exact ContDiffAt.add (ContDiffAt.add (by fun_prop) (h.fst.smul (by fun_prop)))
      (h.snd.smul contDiffAt_const)
  obtain ⟨B,hb,fb⟩ := g.observable hh hp x y (arc p) smooth
  refine ⟨max A B,le_max_of_le_left ha,?_⟩
  filter_upwards [fa,fb] with e f l
  exact ⟨f.1,l.1,fun t ht => ⟨(f.2 t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg e)),
    (l.2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg e))⟩⟩

end Flow
end PlasmaLean.Circular.Construction
