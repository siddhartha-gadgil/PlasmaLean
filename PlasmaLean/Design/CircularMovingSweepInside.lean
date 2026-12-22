/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepPeriodMetric

/-! # A uniform complex chart for the pinned family near the central torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy


variable {Y : ℝ → ℂ → Angles} {γ b D δ : ℝ} {T : Plane → Plane} {O : Set (ℂ × Angles)}

theorem offset_six (d : SectionWitness F R z ι) (pg : 0 < γ) {y : ℝ}
    (fy : y ∈ retained γ 3) : offset d y/(2*π) ∈ retained γ 6 :=
  fun j hj k => (div_le_div_of_nonneg_left pg.le (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hj : (1:ℝ) ≤ j) (by norm_num : 3 ≤ 6))).trans
      (retained_offset d fy j hj k)

theorem PinnedStrip.inside_box
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (pb : 0 < b) (pd : 0 < δ) (pg : 0 < γ) (hx : x ∈ retained γ 3)
    (op : IsOpen O) (chart : ∀ q ∈ box, ((q.2:ℂ),sweepArg d Y x (embedPoint q)) ∈ O) :
    ∃ (ε : ℝ) (U : Set Angles), 0 < ε ∧ IsOpen U ∧ MapsTo embedPoint box U ∧
      (∀ z ∈ U, ‖z.2‖ ≤ π+1) ∧
      (∀ y ∈ threeWindow γ ε x, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6) ∧
      ∀ y ∈ threeWindow γ ε x, ∀ z ∈ U,
        |((y:ℂ)*z.2-z.1).im| < b ∧ (z.2,sweepArg d Y y z) ∈ O := by
  have ctr : |offset d x-offset d x| < δ ∧ offset d x/(2*π) ∈ retained γ 6 :=
    ⟨by simpa using pd,offset_six d pg hx⟩
  let C := embedPoint '' box
  have cp : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous embedPoint by unfold embedPoint; fun_prop)
  let φ := fun p : ℝ × Angles => (p.1:ℂ)*p.2.2-p.2.1
  let g := fun p : ℝ × Angles => (p.2.2, Y (offset d x) (φ p))
  let a := fun p : ℝ × Angles => |offset d p.1-offset d x|
  let V := {p : ℝ × Angles | ‖p.2.2‖ < π+1 ∧ a p < δ ∧ |(φ p).im| < b ∧
    (p.1 ∈ retained γ 3 → (p.2.2,sweepArg d Y p.1 p.2) ∈ O)}
  have cv : Continuous φ := by unfold φ; fun_prop
  have ca : Continuous a := by unfold a offset; fun_prop
  have sub : ({x} : Set ℝ) ×ˢ C ⊆ interior V := by
    rintro ⟨y,z⟩ ⟨hy,⟨q,hq,rfl⟩⟩
    change y = x at hy
    subst y
    let p := (x,embedPoint q)
    have real : |(φ p).im| < b := by simp [φ,p,embedPoint,pb]
    have tm : ‖p.2.2‖ < π+1 := by
      have e : |q.2| ≤ π := abs_le.mpr hq.2
      simpa [p,embedPoint] using e.trans_lt (lt_add_one π)
    have cg : ContinuousAt g p := continuousAt_snd.snd.prodMk
      (((h.2.1 _ ctr).1.2.2 _ real).continuousAt.comp cv.continuousAt)
    have mo : g p ∈ O := chart q hq
    obtain ⟨u,pu,co⟩ := Metric.isOpen_iff.mp op (g p) mo
    have sm : ContinuousAt (fun w => D*a w + dist (g w) (g p)) p :=
      (ca.continuousAt.const_mul D).add (cg.dist continuousAt_const)
    have ct : Continuous (fun w : ℝ × Angles => ‖w.2.2‖) := by fun_prop
    have ci : Continuous (fun w => |(φ w).im|) := by fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ w in 𝓝 p, w ∈ V
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds tm),
      ca.continuousAt.eventually (gt_mem_nhds (show a p < δ from ctr.1)),
      ci.continuousAt.eventually (gt_mem_nhds real),
      sm.eventually (gt_mem_nhds (show D*a p + dist (g p) (g p) < u by simp [a,p,pu]))] with w ht ha hz he
    refine ⟨ht,ha,hz,?_⟩
    intro fw
    apply co
    rw [mem_ball]
    refine (dist_triangle _ (g w) _).trans_lt (lt_of_le_of_lt
      (add_le_add_left ?_ _) he)
    rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg),dist_eq_norm]
    exact h.2.2 _ ctr _ ⟨ha,offset_six d pg fw⟩ _ hz
  obtain ⟨J,U,oj,ou,mj,mu,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior sub
  obtain ⟨ε,pe,sm⟩ := nhds_basis_closedBall.mem_iff.mp (oj.mem_nhds (mj (mem_singleton x)))
  have near {y} (hy : y ∈ threeWindow γ ε x) : y ∈ J :=
    sm (by rw [mem_closedBall,Real.dist_eq]; exact hy.2)
  have q₀ : (0:Plane) ∈ box := by rw [box,mem_prod]; simp [pi_pos.le]
  have mem {y z} (h₁ : y ∈ J) (h₂ : z ∈ U) : (y,z) ∈ V := interior_subset (inc ⟨h₁,h₂⟩)
  exact ⟨ε,U,pe,ou,image_subset_iff.mp mu,
    fun z hz => (mem (mj (mem_singleton x)) hz).1.le,
    fun y hy => ⟨(mem (near hy) (mu (mem_image_of_mem _ q₀))).2.1,offset_six d pg hy.1⟩,
    fun y hy z hz => ⟨(mem (near hy) hz).2.2.1,(mem (near hy) hz).2.2.2 hy.1⟩⟩

theorem SweepChart.raise {M : ℝ} {G : ℂ × Angles → Vector3} (h : SweepChart O M G) :
    SweepChart O (max M (π+1)) G where
  analytic := h.analytic
  bd := fun p hp => (h.bd p hp).trans (le_max_left _ _)
  lip := fun p hp q hq =>
    (h.lip p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem PinnedStrip.inside
    (h : PinnedStrip T H f (offset d x) γ r b D δ Y)
    (pb : 0 < b) (pD : 0 < D) (pd : 0 < δ) (pg : 0 < γ) (hx : x ∈ retained γ 3)
    (op : IsOpen O) (chart : ∀ q ∈ box, ((q.2:ℂ),sweepArg d Y x (embedPoint q)) ∈ O) :
    ∃ (w A ε ρ : ℝ) (U S : Set Angles), 0 < w ∧ 0 < A ∧ 0 < ε ∧ 0 < ρ ∧
      PinnedStrip T H f (offset d x) γ r w D δ Y ∧
      IsOpen U ∧ MapsTo embedPoint box U ∧ IsOpen S ∧ MapsTo embedPoint box S ∧
      (∀ z ∈ S, ball z ρ ⊆ U) ∧ (∀ z ∈ U, ‖z.2‖ ≤ π+1) ∧
      (∀ y ∈ threeWindow γ ε x, |offset d y-offset d x| < δ ∧ offset d y/(2*π) ∈ retained γ 6) ∧
      (∀ y ∈ threeWindow γ ε x, ∀ z ∈ U,
        |((y:ℂ)*z.2-z.1).im| < w ∧ (z.2,sweepArg d Y y z) ∈ O) ∧
      ∀ y ∈ threeWindow γ ε x, ∀ t : ℂ, |t.im| < w → ‖deriv (Y (offset d y)) t‖ ≤ A := by
  obtain ⟨w,A,pw,pa,hw,sl⟩ := h.slopes pb pD pd (offset_six d pg hx)
  obtain ⟨ε,U,pe,ou,cu,tm,win,ins⟩ := hw.inside_box pw pd pg hx op chart
  obtain ⟨a,ha,sub⟩ := box_radius ou cu
  let S := thickening (a/2) (embedPoint '' box)
  refine ⟨w,A,ε,a/2,U,S,pw,pa,pe,half_pos ha,hw,ou,cu,isOpen_thickening,?_,?_,
    tm,win,ins,fun y hy => sl _ (win y hy)⟩
  · intro p hp
    exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hp,by simpa using half_pos ha⟩
  intro z hz u hu
  obtain ⟨_,⟨p,hp,rfl⟩,e⟩ := mem_thickening_iff.mp hz
  apply sub p hp
  rw [mem_ball] at hu ⊢
  linarith [dist_triangle u z (embedPoint p)]

end Persist
end PlasmaLean.Circular.Construction.Flow
