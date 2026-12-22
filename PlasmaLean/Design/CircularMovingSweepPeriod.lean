/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepGuard

/-! # Periodic continuation from a compact angular box -/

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


theorem box_patch {h : Label} {F : Angular} {S : Set Angles}
    (ha : AnalyticOnNhd ℝ h univ) (an : AnalyticOnNhd ℂ F S)
    (eq : ∀ p ∈ box, F (embedPoint p) = (h p : ℂ))
    {p : Plane} (m : p ∈ box) {r : ℝ} (pr : 0 < r) (sub : ball (embedPoint p) r ⊆ S) :
    Newton.Patch h p r F := by
  have a : AnalyticOnNhd ℝ (fun q => F (embedPoint q)) (ball p r) := by
    intro q hq
    have mem : embedPoint q ∈ ball (embedPoint p) r := by rwa [mem_ball,embed_dist]
    exact ((an _ (sub mem)).restrictScalars (𝕜 := ℝ)).comp (Cauchy.base.analyticAt q)
  have b : AnalyticOnNhd ℝ (fun q => (h q : ℂ)) (ball p r) :=
    fun q _ => (Complex.ofRealCLM.analyticAt _).comp (ha q trivial)
  have cl : p ∈ closure (interior box) := by
    rw [box,interior_prod_eq,interior_Icc,closure_prod_eq,
      closure_Ioo (by linarith [pi_pos] : -π ≠ π)]
    exact m
  obtain ⟨q,iq,dq⟩ := Metric.mem_closure_iff.mp cl r pr
  have hq : q ∈ ball p r := by rwa [mem_ball,dist_comm]
  have same := a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball p r).isPreconnected hq
    ((isOpen_interior.eventually_mem iq).mono (fun y hy => eq y (interior_subset hy)))
  refine ⟨fun z hz => (an _ (sub hz)).differentiableAt,?_⟩
  intro q h
  rw [mem_ball,embed_dist] at h
  exact same h

theorem box_radius {S : Set Angles} (op : IsOpen S) (inc : MapsTo embedPoint box S) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ box, ball (embedPoint p) r ⊆ S := by
  have cp : IsCompact (embedPoint '' box) :=
    (isCompact_Icc.prod isCompact_Icc).image (show Continuous embedPoint by unfold embedPoint; fun_prop)
  obtain ⟨r,pr,sub⟩ := cp.exists_thickening_subset_open op (image_subset_iff.mpr inc)
  exact ⟨r,pr,fun p hp _ h => sub (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hp,h⟩)⟩

theorem turn_box {r : ℝ} {z : Angles} (hz : z ∈ Newton.strip r) :
    ∃ (u : Plane) (p : Plane), p ∈ box ∧ z-embedPoint u ∈ ball (embedPoint p) r ∧
      ∀ h : Label, (∀ x y, h (x+2*π,y) = h (x,y)) → (∀ x y, h (x,y+2*π) = h (x,y)) →
        ∀ q : Plane, h (q+u) = h q := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.1.re (-π)
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z.2.re (-π)
  rw [show -π+2*π = π by ring] at hm hn
  let u : Plane := (m • (2*π), n • (2*π))
  let v := z-embedPoint u
  refine ⟨u,(v.1.re,v.2.re),?_,?_,?_⟩
  · rw [box,mem_prod]
    simpa [v,u,embedPoint] using
      And.intro (Ico_subset_Icc_self hm) (Ico_subset_Icc_self hn)
  · change dist v (embedPoint (v.1.re,v.2.re)) < r
    rw [Prod.dist_eq,max_lt_iff]
    have e (a : ℂ) : dist a (a.re : ℂ) = |a.im| := by
      rw [dist_eq_norm,show a-(a.re:ℂ) = (a.im:ℂ)*Complex.I by apply Complex.ext <;> simp,norm_mul]
      simp
    simp only [embedPoint,e]
    simpa [v,embedPoint] using (show |z.1.im| < r ∧ |z.2.im| < r from hz)
  intro h pa pu q
  have a : Function.Periodic (fun t => h (t,q.2+u.2)) (2*π) := fun t => pa t _
  have b : Function.Periodic (fun t => h (q.1,t)) (2*π) := fun t => pu _ t
  exact ((a.zsmul m) q.1).trans ((b.zsmul n) q.2)

end Persist
end PlasmaLean.Circular.Construction.Flow
