/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPatch
import all PlasmaLean.Design.CircularMovingPatch

/-! # Complex patches with a small return defect -/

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
open RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {x : Plane} {r M : ℝ}

theorem near_patch (pr : 0 < r) (pm : 0 < M) :
    ∃ a C e : ℝ, 0 < a ∧ 0 < C ∧ 0 < e ∧
    ∀ {f : ℝ → ℝ} {T : Plane → Plane} {ρ : Plane → ℝ} {b : ℝ},
      0 < b → Continuous f → Function.Periodic f (2*π) →
      AnalyticOnNhd ℝ T (band f b) → degree T → Preserves (band f b) T ρ →
      (∀ t, ∃ y, dist (T (t,f t)) (y,f y) < e) →
      (∀ t ∈ Icc (0:ℝ) (2*π), HolDisk T (t,f t) r M ∧ HolScalar ρ (t,f t) r M ∧ r ≤ ρ (t,f t)) →
      ∃ P q, HolPatch (band f b) T ρ P q ∧
        ∀ t : ℝ, ∀ y ∈ closedBall (embedPoint (t,f t)) a, RotationSeries.Patch P q y C := by
  obtain ⟨u,pu,ur,low⟩ := uniform_gap pr pm.le pr
  let D := max M (r/2)⁻¹
  have md : M ≤ D := le_max_left _ _
  obtain ⟨a,C,pa,pc,get⟩ := patch_bounds (half_pos pu) (pm.trans_le md)
  refine ⟨a,C,u/2,pa,pc,half_pos pu,?_⟩
  intro f T ρ b pb cf pf atT deg ar inv disk
  obtain ⟨P,ret,agree,an,glue⟩ := return_glue deg
  obtain ⟨F,den,eq,af,scalar⟩ := density_glue ar.1
  let q := fun z => (F z)⁻¹
  have per : Function.Periodic q ((2*π,0):Angles) := fun z => congrArg Inv.inv (den z)
  have real (x) : q (embedPoint x) = ((ρ x)⁻¹ : ℝ) := by simp [q,eq]
  have ap (x) (hx : x ∈ band f b) := an x (atT x hx)
  have aq (x) (hx : x ∈ band f b ∪ T '' band f b) : AnalyticAt ℂ q (embedPoint x) := by
    obtain ⟨c,p⟩ := ar.2.2.2.2.1 x hx
    exact (af x c).inv (by rw [eq]; exact_mod_cast p.ne')
  have law := hol_law (band_open cf b) atT ar agree real ap aq
  refine ⟨P,q,⟨ret,per,agree,real,ap,fun x hx =>
    local_patch (ap x hx) (aq x (Or.inl hx)) ?_ (law x hx)⟩,?_⟩
  · rw [real]
    exact_mod_cast inv_ne_zero (ar.2.2.2.2.1 x (Or.inl hx)).2.ne'
  have small {x : Angles} : ball x u ⊆ ball x r := ball_subset_ball ur
  have db := periodic_disk (r := u) (M := D) pf ret (by
    intro t ht x
    obtain ⟨a,b⟩ := glue (disk t ht).1
    exact ⟨fun z hz => a z (small hz),fun z hz => by
      unfold x at *
      rw [agree]
      exact (b z (small hz)).trans md⟩)
  have dq := periodic_scalar_disk (r := u) (M := D) pf per (by
    intro t ht x
    obtain ⟨a,b⟩ := scalar (disk t ht).2.1
    have m : r ≤ ‖F x‖ := by
      simp only [x,eq,Complex.norm_real,Real.norm_eq_abs]
      exact (disk t ht).2.2.trans (le_abs_self _)
    have bound := low F x a b m
    have nz (z) (hz : z ∈ ball x u) := norm_pos_iff.mp ((half_pos pr).trans_le (bound z hz))
    refine ⟨fun z hz => (a z (small hz)).inv (nz z hz),?_⟩
    intro z hz
    simp only [q,norm_inv,inv_inv]
    exact ⟨(inv_anti₀ (half_pos pr) (bound z hz)).trans (le_max_right _ _),
      (b z (small hz)).trans md,inv_ne_zero (nz z hz)⟩)
  intro t
  have sub {x : Angles} : ball x (u/2) ⊆ ball x u := ball_subset_ball (half_le_self pu.le)
  refine get (fun z h => (db t).1 z (sub h)) (fun z h => (db t).2 z (sub h))
    (fun z h => (dq t).1 z (sub h)) (fun z h => (dq t).2 z (sub h)) ?_ (law _ (by simp [band,pb]))
  rw [agree]
  obtain ⟨y,hy⟩ := inv t
  intro z hz
  apply (dq y).1
  rw [mem_ball] at hz ⊢
  apply (dist_triangle z (embedPoint (T (t,f t))) _).trans_lt
  rw [embed_dist]
  linarith

end Persist
end PlasmaLean.Circular.Construction.Flow
