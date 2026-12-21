/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistPeriods
public import PlasmaLean.Design.CircularPersistCyl
public import PlasmaLean.Design.CircularPersistSlice

/-! # Exact angular trajectories for a prescribed winding -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem point_slice (R z : ℝ → ℝ → ℝ) (q : Plane) :
    point (q.2,slice R z q) = torusMap R z q := by
  have e := cyl_position q.2 (slice R z q)
  simpa [slice,point,torusMap] using e.symm

theorem winding_path (h : IrrationalTorus p R z ι)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (a : WindingTrace (torusMap R z) B t x r b) (pr : 0 < r)
    (ag : AnalyticOnNhd ℝ g univ) (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (vac : VacuumField V W) (cov : range (torusMap R z) ⊆ V)
    (val : ∀ q, W (torusMap R z q) = a.X q) (s : ℝ) :
    Path W (2*π) (slice R z (g (s,0),0))
      (fun u => slice R z (relabel g (s+u*x,u))) := by
  let l := fun u => (s+u*x,u)
  let y := slice R z ∘ relabel g ∘ l
  have ar : AnalyticOnNhd ℝ (relabel g) univ := fun q _ => (ag q trivial).prod analyticAt_snd
  refine ⟨by simp [relabel],?_⟩
  intro u _
  have dl : HasDerivAt l (x,1) u := by
    simpa [l] using ((((hasDerivAt_id' u).mul_const x).const_add s).prodMk (hasDerivAt_id' u))
  let q := relabel g (l u)
  obtain ⟨w,pw,e⟩ := straight a pr ak ag right (l u)
  have d := ((ak q trivial).comp (f := relabel g) (ar (l u) trivial)).differentiableAt.hasFDerivAt
  have dy : DifferentiableAt ℝ y u := (slice_analytic ak q trivial).differentiableAt.comp (f := relabel g ∘ l) u
    ((ar (l u) trivial).differentiableAt.comp u dl.differentiableAt)
  have eq (v) : point (v,y v) = torusMap R z (relabel g (l v)) := point_slice _ _ _
  have line : HasDerivAt (fun v => point (v,y v)) (w⁻¹ • W (point (u,y u))) u := by
    simp_rw [eq]
    rw [val,← e]
    exact d.comp_hasDerivAt u dl
  have rad : 0 < 1+(y u).1 := by
    change 0 < 1+(R q.1 q.2-1)
    rw [add_sub_cancel]
    exact (h.2.1 1 one_pos).R_pos _ _
  obtain ⟨p',der⟩ := cylindrical (pr.trans_le pw) rad dy line
  have m : point (u,y u) ∈ V := eq u ▸ cov (mem_range_self _)
  exact ⟨der,(speed_analytic vac m p').contDiffAt⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
