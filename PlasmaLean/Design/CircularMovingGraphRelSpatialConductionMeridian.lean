/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionReference

/-! # Meridional cuts of the cylindrical plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- The cut is the meridional half-plane x₀ > 0, x₁ = 0, with normal e₁.
Use smooth weights of the transverse coordinate to average over parallel
cuts. No values on a single plane are extracted from an L² class. -/
def cut (f : ℝ → ℝ) (z : Space) : Space :=
  if 0 < z 0 then f (z 1) • coordVec 1 else 0

structure Profile (h : ℝ) (f : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 2 f
  support : ∀ s, h ≤ |s| → f s = 0

/-- The class includes nonnegative unit-mass averages of arbitrarily
small positive width. -/
theorem normalized {h : ℝ} (p : 0 < h) :
    ∃ f, Profile h f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨h/2,h,half_pos p,half_lt_self p⟩
  refine ⟨b.normed volume,⟨by simpa using b.contDiff_normed (μ:=volume) (n:=2),?_⟩,
    b.nonneg_normed,b.integral_normed⟩
  intro s hs
  by_contra e
  have m : s ∈ Function.support (b.normed volume) := e
  rw [b.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at m
  exact hs.not_gt m

variable {h : ℝ} {f : ℝ → ℝ}

private theorem on_positive (cf : ContDiff ℝ 2 f) :
    let F := fun z : Space => f (z 1) • coordVec 1
    ContDiff ℝ 2 F ∧ ∀ z, fieldCurl F z = 0 := by
  intro F
  let e := (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)
  refine ⟨(cf.comp e.contDiff).smul contDiff_const,?_⟩
  intro z
  have d := ((cf.differentiable (by norm_num) (e z)).hasFDerivAt.comp z
    e.hasFDerivAt).smul (hasFDerivAt_const (coordVec 1) z)
  rw [fieldCurl,show fderiv ℝ F z = _ from d.fderiv]
  ext i
  fin_cases i <;> simp [e,curlOp,coordVec]

theorem Profile.closed (a : Profile h f) (p : 0 < h) {z : Space}
    (m : h^2 < z 0 ^ 2 + z 1 ^ 2) :
    ContDiffAt ℝ 2 (cut f) z ∧ fieldCurl (cut f) z = 0 := by
  by_cases hz : 0 < z 0
  · let F := fun y : Space => f (y 1) • coordVec 1
    have e : cut f =ᶠ[𝓝 z] F := by
      filter_upwards [(show Continuous (fun y : Space => y 0) by fun_prop).continuousAt
        |>.eventually (lt_mem_nhds hz)] with y hy
      exact ite_eq_left hy
    have b := on_positive a.regular
    exact ⟨b.1.contDiffAt.congr_of_eventuallyEq e,by
      rw [fieldCurl,e.fderiv_eq]; exact b.2 z⟩
  have e : cut f =ᶠ[𝓝 z] fun _ => 0 := by
    rcases (not_lt.mp hz).eq_or_lt with eq|lt
    · rw [eq,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,sq_lt_sq,abs_of_pos p] at m
      filter_upwards [(show Continuous (fun y : Space => |y 1|) by fun_prop).continuousAt
        |>.eventually (lt_mem_nhds m)] with y hy
      simp [cut,a.support _ (le_of_lt hy)]
    filter_upwards [(show Continuous (fun y : Space => y 0) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds lt)] with y hy
    exact ite_eq_right (not_lt.mpr (le_of_lt hy))
  exact ⟨contDiffAt_const.congr_of_eventuallyEq e,by simp [fieldCurl,e.fderiv_eq,curlOp]⟩

/-- A single half-width works for all sufficiently large machines and
all test profiles, even when chosen after fixing the size. -/
def Ready (v : TraceVacuum l j A₀ B₀ D₀ E₀) (W : Set Space) (h Λ : ℝ) : Prop :=
  0 < Λ ∧ ∀ f, Profile h f → ∃ A, (∀ z ∉ W, A z = 0) ∧
    Probe v Λ (scale Λ A) ∧ EqOn (scale Λ A) (scale Λ (cut f)) (carrier v Λ)

theorem meridian (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ Λ : ℝ in atTop, Ready v W h Λ := by
  let rho := fun z : Space => z 0 ^ 2 + z 1 ^ 2
  have cr : Continuous rho := by unfold rho; fun_prop
  obtain ⟨y,hy,min⟩ := v.dom.co.exists_isMinOn
    ⟨_,subset_closure (v.dom.nested w.pressure.2.1)⟩ cr.continuousOn
  have py : 0 < rho y := body_axial v hy
  let h := √(rho y)/2
  have p : 0 < h := half_pos (Real.sqrt_pos.mpr py)
  have b : h^2 < rho y := by
    unfold h
    rw [div_pow,Real.sq_sqrt py.le]
    linarith
  let Ω := W ∩ {z | h^2 < rho z}
  have op : IsOpen Ω := w.wall.op.inter (isOpen_lt continuous_const cr)
  have sub : closure (core v.S v.w) ⊆ Ω :=
    fun _ hz => ⟨w.gap hz,b.trans_le (min hz)⟩
  obtain ⟨δ,pδ,ext⟩ := reference_exists op (W:=W) inter_subset_left sub
  refine ⟨h,p,?_⟩
  filter_upwards [eventually_gt_atTop 0,carrier_eventually v pδ] with Λ pl c
  refine ⟨pl,?_⟩
  intro f hf
  obtain ⟨A,a⟩ := ext (cut f)
    (fun _ hz => (hf.closed p hz.2).1.contDiffWithinAt) (fun _ hz => (hf.closed p hz.2).2)
  exact ⟨A,a.supp,a.ready pl c⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
