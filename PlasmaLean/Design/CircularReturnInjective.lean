/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularIsolation

/-! # Local injectivity of the circular return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter Topology Metric

variable {p : Poly}

/-- The nonlinear one-turn return in physical coordinates. -/
def returnMap (g : Flow p (2*π)) (z : Plane) := g.u z (2*π)

/-- Small launches stay in a common Lipschitz tube. Uniqueness for the
terminal value problem then recovers the launch from the endpoint. -/
theorem endpoint_inj {T : ℝ} (g : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (hT : 0 ≤ T) : ∃ s ∈ 𝓝 (0:Plane), InjOn (fun z => g.u z T) s := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp T
  have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc_left (neg_nonpos.mpr hT)
  have good : ∀ᶠ z in 𝓝 (0:Plane), g.u z 0 = z ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt (g.u z) (speed p t (g.u z t)) t ∧ g.u z t ∈ closedBall (0:Plane) r := by
    filter_upwards [g.solution,g.small hh hp r hr] with z hs hm
    refine ⟨hs.1,fun t ht => ⟨(hs.2 t (sub ht)).1,?_⟩⟩
    simpa using (hm t (sub ht)).le
  refine ⟨_,good,?_⟩
  intro x hx y hy he
  have eq : EqOn (g.u x) (g.u y) (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_left (v := speed p) (s := fun _ => closedBall 0 r)
      (K := K) (fun t ht => (reg t (sub (Ioc_subset_Icc_self ht))).1)
      (fun t ht => (hx.2 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hx.2 t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hx.2 t (Ioc_subset_Icc_self ht)).2)
      (fun t ht => (hy.2 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hy.2 t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hy.2 t (Ioc_subset_Icc_self ht)).2) he
  exact hx.1.symm.trans ((eq (left_mem_Icc.mpr hT)).trans hy.1)

/-- The full-turn map is injective on a neighborhood of the axis. -/
theorem return_inj (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ s ∈ 𝓝 (0:Plane), InjOn g.returnMap s := g.endpoint_inj hh hp (by positivity)


/-- The negative turn tends to the axis as the launch approaches the axis. -/
theorem reverse_limit (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    Tendsto (fun z => g.u z (-(2*π))) (𝓝 (0:Plane)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [g.small hh hp δ hd] with z hz
  rw [dist_zero_right]
  exact hz _ ⟨le_rfl,neg_le_self (by positivity)⟩

/-- Periodicity identifies a trajectory shifted from the preceding turn
with the forward trajectory launched at its initial point. -/
theorem return_reverse (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ᶠ z in 𝓝 (0:Plane), g.returnMap (g.u z (-(2*π))) = z := by
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  have sub : Icc 0 (2*π) ⊆ Icc (-(2*π)) (2*π) :=
    Icc_subset_Icc_left (neg_nonpos.mpr (by positivity))
  have shift (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : t-2*π ∈ Icc (-(2*π)) (2*π) := by
    constructor <;> linarith [ht.1,ht.2,pi_pos]
  have per (t : ℝ) (x : Plane) : speed p (t-2*π) x = speed p t x := by
    simp only [speed,velocity,position,circle,radial,angular,sin_sub_two_pi,cos_sub_two_pi]
  have good := g.solution.and (g.small hh hp r hr)
  filter_upwards [good,(g.reverse_limit hh hp).eventually good] with z hz hx
  let x := g.u z (-(2*π))
  let u := fun t => g.u z (t-2*π)
  have du (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : HasDerivAt u (speed p t (u t)) t := by
    have hd := (hz.1.2 _ (shift t ht)).1
    rw [per] at hd
    simpa only [Function.comp_def,one_smul,u] using
      hd.scomp t ((hasDerivAt_id' t).sub_const (2*π))
  have dx (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
      HasDerivAt (g.u x) (speed p t (g.u x t)) t := (hx.1.2 t (sub ht)).1
  have init : g.u x 0 = u 0 := by simpa only [u,zero_sub] using hx.1.1
  have eq : EqOn (g.u x) u (Icc 0 (2*π)) :=
    ODE_solution_unique_of_mem_Icc_right (v := speed p) (s := fun _ => closedBall 0 r)
      (K := K) (fun t ht => (reg t (sub (Ico_subset_Icc_self ht))).1)
      (fun t ht => (dx t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by simpa using (hx.2 t (sub (Ico_subset_Icc_self ht))).le)
      (fun t ht => (du t ht).continuousAt.continuousWithinAt)
      (fun t ht => (du t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by simpa [u] using (hz.2 _ (shift t (Ico_subset_Icc_self ht))).le) init
  simpa only [u,x,sub_self,hz.1.1,returnMap] using eq (right_mem_Icc.mpr (by positivity))

/-- Images of axis neighborhoods are axis neighborhoods under the return. -/
theorem return_open (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∀ s ∈ 𝓝 (0:Plane), g.returnMap '' s ∈ 𝓝 (0:Plane) := by
  intro s hs
  filter_upwards [(g.reverse_limit hh hp).eventually hs,g.return_reverse hh hp] with z hz he
  exact ⟨_,hz,he⟩

end PlasmaLean.Circular.Construction.Flow
