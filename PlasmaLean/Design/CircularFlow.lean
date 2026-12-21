/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularTarget
public import PlasmaLean.Design.CircularTrajectories
public import PlasmaLean.Theory.Circular.FlowVariation
public import PlasmaLean.Theory.Circular.UniformDefect

/-! # Nonlinear angular trajectories and their first variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- A single family of nonlinear trajectories for all small launch offsets.
The derivative estimate is uniform in angle for each launch direction. -/
structure Flow (p : Poly) (T : ℝ) where
  u : Plane → ℝ → Plane
  solution : ∀ᶠ z in 𝓝 (0 : Plane), u z 0 = z ∧ ∀ t ∈ Icc (-T) T,
    HasDerivAt (u z) (speed p t (u z t)) t ∧ 0 < 1+(u z t).1 ∧
      1/2 < angular t (target p (position t (u z t).1 (u z t).2))
  zero : ∀ t ∈ Icc (-T) T, u 0 t = 0
  smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,0)
  estimate : ∀ x y c : ℝ, 0 < c → ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T,
    ‖u (e • (x,y)) t - e • displacement x y t‖ ≤ c * ‖e‖
  launch : ∀ x y t : ℝ, t ∈ Icc (-T) T →
    HasDerivAt (fun e : ℝ => u (e • (x,y)) t) (displacement x y t) 0

variable {p : Poly} {T : ℝ}

/-- Existence on every prescribed compact interval. The launch neighborhood
may shrink as the interval grows. -/
theorem flow_exists (hh : IsHarmonic p) (hp : Seed.Fits p) (hT : 0 ≤ T) :
    Nonempty (Flow p T) := by
  obtain ⟨r,K,u,hr,reg,sol⟩ := trajectories hh hp hT
  have variation (x y : ℝ) :
      (∀ c : ℝ, 0 < c → ∀ᶠ e : ℝ in 𝓝 0, ∀ t ∈ Icc (-T) T,
        ‖u (e • (x,y)) t - e • displacement x y t‖ ≤ c * ‖e‖) ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (fun e : ℝ => u (e • (x,y)) t)
        (displacement x y t) 0 := by
    let R := displacement x y
    let D := fun t => deriv (fun e : ℝ => speed p t (e • R t)) 0
    have dr : ∀ t ∈ Icc (-T) T, HasDerivAt R (D t) t :=
      fun t _ => linearized hh hp x y t
    have cr : Continuous R := continuous_iff_continuousAt.mpr
      (fun t => (linearized hh hp x y t).continuousAt)
    have hd := FlowVariation.uniform_defect (F := speed p) (isCompact_Icc (a := -T) (b := T))
      (fun t ht => (reg t ht).2) (fun t => velocity_zero hp t) cr
    let X := fun e : ℝ => u (e • (x,y))
    have hs : ∀ᶠ e : ℝ in 𝓝 0, X e 0 = e • R 0 ∧ ∀ t ∈ Icc (-T) T,
        HasDerivAt (X e) (speed p t (X e t)) t ∧
        ‖speed p t (X e t) - speed p t (e • R t)‖ ≤ (K : ℝ) * ‖X e t - e • R t‖ := by
      have lim : Tendsto (fun e : ℝ => e • (x,y)) (𝓝 0) (𝓝 (0 : Plane)) := by
        have c : Continuous (fun e : ℝ => e • (x,y)) := by fun_prop
        simpa only [zero_smul] using c.tendsto 0
      filter_upwards [lim.eventually sol, FlowVariation.small_ray
        (isCompact_Icc (a := -T) (b := T)) cr hr] with e he hsmall
      have init : R 0 = (x,y) := Prod.ext (Linear.start x y).1 (Linear.start x y).2
      refine ⟨by rw [init]; exact he.1, fun t ht => ⟨(he.2 t ht).2.1,?_⟩⟩
      exact (reg t ht).1.norm_sub_le (he.2 t ht).1 (hsmall t ht)
    exact ⟨FlowVariation.uniform hT K.coe_nonneg dr hs hd,
      FlowVariation.deriv hT K.coe_nonneg dr hs hd⟩
  refine ⟨⟨u,?_,?_,fun t ht => (reg t ht).2,fun x y => (variation x y).1,
    fun x y => (variation x y).2⟩⟩
  · filter_upwards [sol] with z hz
    exact ⟨hz.1,fun t ht => (hz.2 t ht).2⟩
  · intro t ht
    simpa using ((variation 0 0).1 1 one_pos).self_of_nhds t ht

end PlasmaLean.Circular.Construction
