/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWidthConstruction

/-! # Compatibility and injectivity of overlapping angular charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Metric Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

/-- The preceding portion of the arc launched at the return is exactly
the final portion of the original arc viewed one turn earlier. -/
theorem turn_shift (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Ioo (-(2*π)) 0,
      F.u (F.returnMap z) t = F.u z (t+2*π) := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  have sub : Icc (-(2*π)) 0 ⊆ Icc (-(2*π)) (2*π) := Icc_subset_Icc_right two_pi_pos.le
  have shift (t : ℝ) (ht : t ∈ Icc (-(2*π)) 0) : t+2*π ∈ Icc (-(2*π)) (2*π) := by
    constructor <;> linarith [ht.1,ht.2,pi_pos]
  have per (t : ℝ) (x : Plane) : speed p (t+2*π) x = speed p t x := by
    simp only [speed,velocity,position,circle,Axis.radial,angular,sin_add_two_pi,cos_add_two_pi]
  have lim : Tendsto F.returnMap (𝓝 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [F.small hh hp δ hd] with z hz
    rw [dist_zero_right]
    exact hz _ ⟨neg_le_self two_pi_pos.le,le_rfl⟩
  have good := F.solution.and (F.small hh hp r hr)
  filter_upwards [good,lim.eventually good] with z hz hx
  let x := F.returnMap z
  let u := fun t => F.u z (t+2*π)
  have du (t : ℝ) (ht : t ∈ Icc (-(2*π)) 0) : HasDerivAt u (speed p t (u t)) t := by
    have hd := (hz.1.2 _ (shift t ht)).1
    rw [per] at hd
    simpa only [Function.comp_def,one_smul,u] using
      hd.scomp t ((hasDerivAt_id' t).add_const (2*π))
  have dx (t : ℝ) (ht : t ∈ Icc (-(2*π)) 0) :
      HasDerivAt (F.u x) (speed p t (F.u x t)) t := (hx.1.2 t (sub ht)).1
  have init : F.u x 0 = u 0 := by simpa only [x,u,zero_add,returnMap] using hx.1.1
  have eq : EqOn (F.u x) u (Icc (-(2*π)) 0) :=
    ODE_solution_unique_of_mem_Icc_left (v := speed p) (s := fun _ => closedBall 0 r)
      (K := K) (fun t ht => (reg t (sub (Ioc_subset_Icc_self ht))).1)
      (fun t ht => (dx t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dx t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by simpa using (hx.2 t (sub (Ioc_subset_Icc_self ht))).le)
      (fun t ht => (du t ht).continuousAt.continuousWithinAt)
      (fun t ht => (du t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by simpa [u] using (hz.2 _ (shift t (Ioc_subset_Icc_self ht))).le) init
  exact fun _ ht => eq (Ioo_subset_Icc_self ht)

/-- All interior observation angles distinguish launches on a common tube. -/
theorem turn_inj (F : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ U ∈ 𝓝 (0:Plane), ∀ t ∈ Ioo (-(2*π)) (2*π), Set.InjOn (fun z => F.u z t) U := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  have good := F.solution.and (F.small hh hp r hr)
  refine ⟨_,good,?_⟩
  intro t ht x hx y hy he
  have eq : EqOn (F.u x) (F.u y) (Icc (-(2*π)) (2*π)) :=
    ODE_solution_unique_of_mem_Icc (v := speed p) (s := fun _ => closedBall 0 r)
      (K := K) (fun t ht => (reg t (Ioo_subset_Icc_self ht)).1) ht
      (fun t h => (hx.1.2 t h).1.continuousAt.continuousWithinAt)
      (fun t h => (hx.1.2 t (Ioo_subset_Icc_self h)).1)
      (fun t h => by simpa using (hx.2 t (Ioo_subset_Icc_self h)).le)
      (fun t h => (hy.1.2 t h).1.continuousAt.continuousWithinAt)
      (fun t h => (hy.1.2 t (Ioo_subset_Icc_self h)).1)
      (fun t h => by simpa using (hy.2 t (Ioo_subset_Icc_self h)).le) he
  exact hx.1.1.symm.trans ((eq ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).trans hy.1.1)

end PlasmaLean.Circular.Construction.Flow
