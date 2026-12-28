/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialExteriorPeriodGeometry

/-! # One-sided continuation of the exterior circulation to displaced meridians -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
namespace ExteriorPeriod

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}

/-- Agreement is used only off the closed outer body. -/
theorem field_eq (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    {z : Space} (hz : z ∉ closure (core v.S v.w)) :
    v.field H z = (H + v.correction.Y) z := by
  have ho : z ∉ core v.S v.w := fun h => hz (subset_closure h)
  have hi : z ∉ core v.R v.z := fun h => ho (v.dom.nested h)
  simp [TraceVacuum.field,hi,ho]

theorem exterior_vacuum (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) :
    VacuumField (W \ closure (core v.S v.w)) (H + v.correction.Y) := by
  obtain ⟨Ω,vac,inc,_⟩ := w.pressure.2.2.1
  have sub : W ⊆ Ω := subset_closure.trans (w.wall.inside.trans (interior_subset.trans inc))
  have op : IsOpen (W \ closure (core v.S v.w)) := w.wall.op.sdiff isClosed_closure
  exact (vac.mono op (sdiff_subset.trans sub)).add
    (v.correction.vacuum op (fun _ hx h => hx.2 (subset_closure h)))

private theorem along (M : AnglePoint → Space) (c : ContDiff ℝ 2 M)
    (B : Space → Space) (φ : ℝ) :
    meridional M B φ = ∫ t in (0:ℝ)..2*π,
      ⟪B (M (t,φ)),deriv (fun u => M (u,φ)) t⟫ := by
  apply intervalIntegral.integral_congr
  intro t _
  have line : HasDerivAt (fun y : ℝ => (y,φ)) ((1,0) : AnglePoint) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d : HasDerivAt (fun u => M (u,φ)) (fderiv ℝ M (t,φ) (1,0)) t :=
    (c.differentiable (by norm_num) (t,φ)).hasFDerivAt.comp_hasDerivAt t line
  dsimp only
  rw [d.deriv]

/-- Only continuity of the exterior field up to the interface enters
this limit. The chart derivative varies continuously in both variables. -/
private theorem period_continuous (g : RegularMove Ψ) (o : CurvedFace)
    {B : Space → Space} (cb : Continuous B) (φ : ℝ) :
    Continuous (fun r => meridional (offset o Ψ r) B φ) := by
  have c := smooth g o
  have tan (r : ℝ) (q : AnglePoint) : fderiv ℝ (offset o Ψ r) q (1,0) =
      fderiv ℝ (roll o Ψ) (r,q) (0,1,0) := by
    have h := (c.differentiable (by norm_num) (r,q)).hasFDerivAt.comp q
      ((hasFDerivAt_const (𝕜 := ℝ) r q).prodMk (hasFDerivAt_id q))
    exact congrArg (fun A : AnglePoint →L[ℝ] Space => A (1,0)) h.fderiv
  simp only [meridional,tan]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have f : Continuous (fun p : ℝ × ℝ => (p.1,p.2,φ)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  exact ((cb.comp c.continuous).comp f).inner
    (((c.continuous_fderiv (by norm_num)).comp f).clm_apply continuous_const)

/-- The entire homotopy stays in the open vacuum region when both
endpoints have strictly positive offsets. -/
theorem Strip.same (h : Strip v W o Ψ δ) (g : RegularMove Ψ)
    {B : Space → Space} (vac : VacuumField (W \ closure (core v.S v.w)) B)
    {r s : ℝ} (hr : r ∈ Ioc 0 δ) (hs : s ∈ Ioc 0 δ) (φ : ℝ) :
    meridional (offset o Ψ s) B φ = meridional (offset o Ψ r) B φ := by
  let J := fun p : ℝ × ℝ => roll o Ψ ((1-p.1)*r + p.1*s,p.2,φ)
  have c : ContDiff ℝ 2 J := (smooth g o).comp (f := fun p : ℝ × ℝ =>
    ((1-p.1)*r + p.1*s,p.2,φ)) (by fun_prop)
  have per (a t : ℝ) : J (a,t+2*π) = J (a,t) :=
    (periodic o Ψ).1 _ _ _
  have mem (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (t : ℝ) :
      J (a,t) ∈ W \ closure (core v.S v.w) :=
    h.exterior _ (convex_Ioc (𝕜 := ℝ) 0 δ hr hs (sub_nonneg.mpr ha.2) ha.1
      (sub_add_cancel _ _)) (t,φ)
  have cs (a : ℝ) : ContDiff ℝ 2 (offset o Ψ a) :=
    (smooth g o).comp (contDiff_const.prodMk contDiff_id)
  rw [along _ (cs s),along _ (cs r)]
  simpa only [J,offset,sub_self,zero_mul,one_mul,zero_add,sub_zero,add_zero] using
    periodic_homotopy vac vac.isOpen c per mem

/-- Transfer of the actual exterior trace period. No curl assumption is
made on the current sheet or across it. -/
theorem Strip.trace (h : Strip v W o Ψ δ) (g : RegularMove Ψ)
    {B : Space → Space} (vac : VacuumField (W \ closure (core v.S v.w)) B)
    (cb : Continuous B) {r : ℝ} (hr : r ∈ Ioc 0 δ) (φ : ℝ) :
    meridional (offset o Ψ r) B φ = meridional (torusMap v.S v.w) B φ := by
  rw [← h.anchor]
  have cv := (period_continuous g o cb φ).continuousAt (x := 0)
  refine tendsto_nhds_unique (f := fun s => meridional (offset o Ψ s) B φ)
    (l := 𝓝[>] (0:ℝ)) (tendsto_const_nhds.congr' ?_) (cv.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT h.pos] with s hs
  exact h.same g vac hs hr φ

theorem Strip.launch (h : Strip v W o Ψ δ)
    (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (ch : Continuous H)
    (zero : ZeroPeriod (torusMap v.S v.w) (H + v.correction.Y))
    {r : ℝ} (hr : r ∈ Ioc 0 δ) :
    ZeroPeriod (offset o Ψ r) (H + v.correction.Y) := by
  intro φ
  exact (h.trace w.reg (exterior_vacuum w) (ch.add v.correction.cy.continuous) hr φ).trans
    (zero φ)

end ExteriorPeriod
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
