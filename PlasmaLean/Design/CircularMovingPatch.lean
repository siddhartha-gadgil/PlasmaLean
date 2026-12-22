/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPatchBound

/-! # Uniform complex patches from real-centered disk estimates -/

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

private theorem periodic_disk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Angles → E} {f : ℝ → ℝ} {v : E} (pf : Function.Periodic f (2*π))
    (per : ∀ z, F (z+((2*π,0):Angles)) = F z + v)
    (disk : ∀ t ∈ Icc (0:ℝ) (2*π), let x := embedPoint (t,f t)
      AnalyticOnNhd ℂ F (ball x r) ∧ ∀ z ∈ ball x r, ‖F z-F x‖ ≤ M) :
    ∀ t : ℝ, let x := embedPoint (t,f t)
      AnalyticOnNhd ℂ F (ball x r) ∧ ∀ z ∈ ball x r, ‖F z-F x‖ ≤ M := by
  intro t x
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  let a := n • ((2*π,0):Angles)
  have center : embedPoint (t-n • (2*π), f (t-n • (2*π))) = x-a := by
    rw [pf.sub_zsmul_eq]
    simp [x,a,embedPoint,zsmul_eq_mul]
  have old := disk _ (Ico_subset_Icc_self hn)
  dsimp only at old
  rw [center] at old
  have shift (z : Angles) : F z = F (z-a) + n • v := by
    have e : Function.Periodic (fun k : ℤ => F (z+k • ((2*π,0):Angles)) - k • v) 1 := by
      intro k
      simp only [add_smul,one_smul,← add_assoc,per]
      abel
    have k := e.zsmul (-n) 0
    simp [a,sub_eq_add_neg] at k ⊢
    exact k.symm
  have mem (z) (hz : z ∈ ball x r) : z-a ∈ ball (x-a) r := by
    simpa only [mem_ball,dist_sub_right] using hz
  constructor
  · intro z hz
    exact (((old.1 _ (mem z hz)).comp (f := fun w => w-a) (analyticAt_id.sub analyticAt_const)).add
      analyticAt_const).congr (Eventually.of_forall fun w => (shift w).symm)
  intro z hz
  rw [shift z,shift x,add_sub_add_right_eq_sub]
  exact old.2 _ (mem z hz)

private theorem periodic_scalar_disk {f : ℝ → ℝ}
    (pf : Function.Periodic f (2*π)) (per : Function.Periodic q ((2*π,0):Angles))
    (disk : ∀ t ∈ Icc (0:ℝ) (2*π), let x := embedPoint (t,f t)
      AnalyticOnNhd ℂ q (ball x r) ∧
      ∀ z ∈ ball x r, ‖q z‖ ≤ M ∧ ‖(q z)⁻¹‖ ≤ M ∧ q z ≠ 0) :
    ∀ t : ℝ, let x := embedPoint (t,f t)
      AnalyticOnNhd ℂ q (ball x r) ∧
      ∀ z ∈ ball x r, ‖q z‖ ≤ M ∧ ‖(q z)⁻¹‖ ≤ M ∧ q z ≠ 0 := by
  intro t x
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  let a := n • ((2*π,0):Angles)
  have center : embedPoint (t-n • (2*π), f (t-n • (2*π))) = x-a := by
    rw [pf.sub_zsmul_eq]
    simp [x,a,embedPoint,zsmul_eq_mul]
  have old := disk _ (Ico_subset_Icc_self hn)
  dsimp only at old
  rw [center] at old
  have mem (z) (hz : z ∈ ball x r) : z-a ∈ ball (x-a) r := by
    simpa only [mem_ball,dist_sub_right] using hz
  constructor
  · intro z hz
    exact ((old.1 _ (mem z hz)).comp (f := fun w => w-a) (analyticAt_id.sub analyticAt_const)).congr
      (Eventually.of_forall fun _ => per.sub_zsmul_eq n)
  intro z hz
  simpa only [a,per.sub_zsmul_eq] using old.2 _ (mem z hz)

theorem uniform_patch (pr : 0 < r) (pm : 0 < M) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ {f : ℝ → ℝ} {T : Plane → Plane} {ρ : Plane → ℝ} {b : ℝ},
      0 < b → Continuous f → Function.Periodic f (2*π) →
      AnalyticOnNhd ℝ T (band f b) → degree T → Preserves (band f b) T ρ →
      (∀ t, (T (t,f t)).2 = f (T (t,f t)).1) →
      (∀ t ∈ Icc (0:ℝ) (2*π), HolDisk T (t,f t) r M ∧ HolScalar ρ (t,f t) r M ∧ r ≤ ρ (t,f t)) →
      ∃ P q, HolPatch (band f b) T ρ P q ∧
        ∀ t : ℝ, ∀ y ∈ closedBall (embedPoint (t,f t)) a, RotationSeries.Patch P q y C := by
  obtain ⟨u,pu,ur,low⟩ := uniform_gap pr pm.le pr
  let D := max M (r/2)⁻¹
  have md : M ≤ D := le_max_left _ _
  obtain ⟨a,C,pa,pc,get⟩ := patch_bounds pu (pm.trans_le md)
  refine ⟨a,C,pa,pc,?_⟩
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
  refine get (db t).1 (db t).2 (dq t).1 (dq t).2 ?_ (law _ (by simp [band,pb]))
  rw [agree,show T (t,f t) = ((T (t,f t)).1,f (T (t,f t)).1) from Prod.ext rfl (inv t)]
  exact (dq _).1

end Persist
end PlasmaLean.Circular.Construction.Flow
