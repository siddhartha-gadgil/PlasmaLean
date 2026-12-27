/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases

/-! # Uniform squared-distance density bounds on surface charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry

/-- Each tangent plane has a uniform positive quadratic error from below. -/
def Curved (D : Set Plane) (f : Plane → ℝ) (m : ℝ) :=
  ∀ x ∈ D, ∃ A : Plane →L[ℝ] ℝ, ∀ y ∈ D,
    f x + A (y-x) + m * ‖y-x‖^2 ≤ f y

local instance : (volume : Measure Plane).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

variable {D : Set Plane} {f : Plane → ℝ} {m : ℝ}

theorem Curved.convex (h : Curved D f m) (p : 0 < m) (d : Convex ℝ D) :
    ConvexOn ℝ D f := by
  refine ⟨d,?_⟩
  intro x hx y hy a b ha hb e
  let z := a • x + b • y
  obtain ⟨A,k⟩ := h z (d hx hy ha hb e)
  have i (u) (hu : u ∈ D) : f z + (A u - A z) ≤ f u := by
    rw [← map_sub]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ m * ‖u-z‖^2)).trans (k u hu)
  have g := add_le_add (mul_le_mul_of_nonneg_left (i x hx) ha)
    (mul_le_mul_of_nonneg_left (i y hy) hb)
  have t : A z = a * A x + b * A y := by simp [z]
  change f z ≤ a * f x + b * f y
  linarith [congrArg (fun r => r * f z) e,congrArg (fun r => r * A z) e]

theorem Curved.growth (h : Curved D f m) (p : 0 < m) (d : Convex ℝ D)
    {x : Plane} (hx : x ∈ D) (low : IsMinOn f D x) (y : Plane) (hy : y ∈ D) :
    m * ‖y-x‖^2 ≤ 4*(f y-f x) := by
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz : z ∈ D := d hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  obtain ⟨A,k⟩ := h z hz
  have t : A z = A x/2 + A y/2 := by simp [z]; ring
  have v := k y hy
  have u := k x hx
  rw [map_sub,show y-z = (1/2:ℝ) • (y-x) by unfold z; module,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at v
  rw [map_sub] at u
  have b : f x ≤ f z := low hz
  linarith only [u,v,b,t,mul_nonneg p.le (sq_nonneg ‖x-z‖)]

def sublevel (D : Set Plane) (f : Plane → ℝ) (b : ℝ) := {x ∈ D | f x ≤ b}

def factor (m : ℝ) := 4 / m * volume.real (ball (0:Plane) 1)

theorem Curved.sublevel_bound (h : Curved D f m) (p : 0 < m) (d : Convex ℝ D)
    {x : Plane} (hx : x ∈ D) (low : IsMinOn f D x) {b : ℝ} (l : f x ≤ b) :
    volume.real (sublevel D f b) ≤ factor m * (b-f x) := by
  have u : sublevel D f b ⊆ closedBall x (√(4*(b-f x)/m)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ p,mul_comm]
    linarith [h.growth p d hx low y hy.1,hy.2]
  refine (measureReal_mono u measure_closedBall_lt_top.ne).trans ?_
  rw [Measure.addHaar_real_closedBall (volume : Measure Plane) x (sqrt_nonneg _),
    show Module.finrank ℝ Plane = 2 by simp [Plane],
    sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr l)) p.le)]
  unfold factor
  exact le_of_eq (by ring)

theorem Curved.annulus (h : Curved D f m) (p : 0 < m) (d : Convex ℝ D)
    (c : IsCompact D) (ne : D.Nonempty) (cf : Continuous f) {a b : ℝ} (ab : a ≤ b) :
    volume.real {y ∈ D | f y ∈ Ioc a b} ≤ 2 * factor m * (b-a) := by
  obtain ⟨x,hx,g⟩ := c.exists_isMinOn ne cf.continuousOn
  have fp : 0 ≤ factor m := by unfold factor; positivity
  by_cases l : f x ≤ b
  case neg =>
    have e : {y ∈ D | f y ∈ Ioc a b} = ∅ := eq_empty_of_forall_notMem
      fun y hy => l ((show f x ≤ f y from g hy.1).trans hy.2.2)
    rw [e,measureReal_empty]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ab)
  have mD (t) : IsCompact (sublevel D f t) := c.inter_right (isClosed_le cf continuous_const)
  have e : {y ∈ D | f y ∈ Ioc a b} = sublevel D f b \ sublevel D f a := by
    ext y
    simp only [sublevel,mem_ofPred_eq,mem_Ioc,Set.mem_sdiff]
    grind
  have sub : sublevel D f a ⊆ sublevel D f b := fun _ hy => ⟨hy.1,hy.2.trans ab⟩
  rw [e,measureReal_sdiff sub (mD a).measurableSet (mD b).measure_lt_top.ne]
  have u := h.sublevel_bound p d hx g l
  by_cases a₀ : f x < a
  case neg =>
    have s := le_of_not_gt a₀
    have z : 0 ≤ volume.real (sublevel D f a) := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left (show b-f x ≤ 2*(b-a) by linarith) fp]
  have pos : 0 < b-f x := by linarith
  let r := (a-f x)/(b-f x)
  have rp : 0 ≤ r := div_nonneg (by linarith) pos.le
  have ro : r ≤ 1 := (div_le_one pos).mpr (by linarith)
  have rr : r*(b-f x) = a-f x := div_mul_cancel₀ _ pos.ne'
  have sub' : AffineMap.homothety x r '' sublevel D f b ⊆ sublevel D f a := by
    rintro _ ⟨y,hy,rfl⟩
    have e : AffineMap.homothety x r y = r • y + (1-r) • x := by
      rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
      module
    rw [e]
    refine ⟨d hy.1 hx rp (sub_nonneg.mpr ro) (by ring),?_⟩
    refine ((h.convex p d).2 hy.1 hx rp (sub_nonneg.mpr ro) (by ring)).trans ?_
    rw [smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hy.2 rp]
  have t := measureReal_mono (μ:=volume) sub' (mD a).measure_lt_top.ne
  rw [measureReal_def,Measure.addHaar_image_homothety,show Module.finrank ℝ Plane = 2 by simp [Plane],
    ENNReal.toReal_mul,abs_of_nonneg (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at t
  change r^2 * volume.real (sublevel D f b) ≤ _ at t
  calc
    _ ≤ (1-r^2)*volume.real (sublevel D f b) := by linarith
    _ ≤ (1-r^2)*(factor m * (b-f x)) :=
      mul_le_mul_of_nonneg_left u (by nlinarith)
    _ = (1+r)*factor m * (b-a) := by
      rw [show b-a = (1-r)*(b-f x) by linarith]
      ring
    _ ≤ _ := by gcongr; linarith

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
