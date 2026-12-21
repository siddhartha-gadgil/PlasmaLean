/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStraightening
public import PlasmaLean.Design.CircularThirdDriven
public import PlasmaLean.Theory.Circular.ThirdOrbit
public import PlasmaLean.Theory.Circular.ThirdTrial

/-! # Cubic expansion of the circular return along each launch direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Topology

/-- Any solutions of the second and third variational equations give the
Taylor coefficients of the return along the chosen launch ray. -/
theorem third_expansion_with {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p)
    (hp : Seed.Fits p) {W V : Plane → ℝ → Plane}
    (hw : ∀ z, W z 0 = 0 ∧ ∀ t, HasDerivAt (W z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W z t) + forcing p z.1 z.2 t) t)
    (hv : ∀ z, V z 0 = 0 ∧ ∀ t, HasDerivAt (V z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,V z t) + thirdForcing p W z t) t) :
    ∀ z : Plane, Tendsto (fun e => (e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z (2*π)))
      (𝓝[≠] 0) (𝓝 (V z (2*π))) := by
  intro z
  let D := displacement z.1 z.2
  have hd := first_solution hh hp z.1 z.2
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have cw : Continuous (W z) :=
    continuous_iff_continuousAt.mpr fun t => ((hw z).2 t).continuousAt
  have cV : Continuous (V z) :=
    continuous_iff_continuousAt.mpr fun t => ((hv z).2 t).continuousAt
  have init : D 0 = z := Prod.ext (Linear.start z.1 z.2).1 (Linear.start z.1 z.2).2
  have lim : Tendsto (fun e : ℝ => e • z) (𝓝[≠] 0) (𝓝 (0 : Plane)) := by
    have c : Continuous (fun e : ℝ => e • z) := by fun_prop
    simpa only [zero_smul] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp (2*π)
  have hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), g.ray z.1 z.2 e 0 = e • D 0 ∧
      ∀ t ∈ Icc (-(2*π)) (2*π), HasDerivAt (g.ray z.1 z.2 e)
        (speed p t (g.ray z.1 z.2 e t)) t := by
    filter_upwards [lim.eventually g.solution] with e he
    rw [init]
    exact ⟨he.1,fun t ht => (he.2 t ht).1⟩
  have eq : D (2*π) = monodromy z := by
    norm_num [D,displacement,Linear.R,Linear.Z,monodromy]
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have est := SecondFlow.third_orbit (f := speed p) (D := D) (W := W z) (V := V z)
    hr K.coe_nonneg (fun t ht _ hu _ hv => (reg t ht).1.norm_sub_le hu hv)
    hs (g.ray_small hh hp z.1 z.2) (fun t _ => hd t)
    (hw z).1 (fun t _ => (hw z).2 t) (hv z).1 (fun t _ => (hv z).2 t)
    (SecondFlow.third_trial (f := speed p) isCompact_Icc
      (fun t _ => speed_three hh hp t) (fun t _ => velocity_zero hp t) cd cw cV) η hη
  filter_upwards [est] with e he
  rw [dist_eq_norm,← eq]
  exact he (2*π) ⟨neg_le_self (by positivity),le_rfl⟩

/-- Every fitting harmonic potential has a quadratic correction and a
continuous cubic coefficient for the return on each launch ray. -/
theorem third_expansion {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W V : Plane → Plane, QuadraticMap W ∧ Continuous V ∧ ∀ z : Plane,
      Tendsto (fun e => (e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z))
        (𝓝[≠] 0) (𝓝 (V z)) := by
  obtain ⟨W,V,hw,qw,_,hv,cv⟩ := third_solution hh hp
  refine ⟨fun z => W z (2*π),fun z => V z (2*π),?_,cv _,?_⟩
  · intro z
    dsimp only
    rw [show W z (2*π) = _ from qw (2*π) z]
    module
  exact g.third_expansion_with hh hp hw hv


end PlasmaLean.Circular.Construction.Flow
