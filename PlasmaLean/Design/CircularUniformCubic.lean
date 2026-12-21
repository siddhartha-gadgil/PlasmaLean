/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCubicExpansion
public import PlasmaLean.Design.CircularIsolation

/-! # Uniform polynomial expansion of the return on compact launch sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter Topology

private theorem compact_launch {S : Set Plane} (hs : IsCompact S)
    {P : Plane → Prop} (h : ∀ᶠ z in 𝓝 (0 : Plane), P z) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ z ∈ S, P (e • z) := by
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  have small : ∀ᶠ e in 𝓝 (0:ℝ), ‖e‖ * M < δ :=
    (show ContinuousAt (fun e : ℝ => ‖e‖ * M) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with e he z hz
  apply ball
  rw [Metric.mem_ball,dist_zero_right,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hm z hz) (norm_nonneg e)).trans_lt he

/-- One pair of homogeneous polynomial coefficients works uniformly over
every compact set of directions, including the unit sphere. -/
theorem uniform_cubic {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W V : Plane → Plane, QuadraticMap W ∧ CubicMap V ∧
      ∀ S : Set Plane, IsCompact S → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S,
        ‖(e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z) - V z‖ < δ := by
  obtain ⟨W,V,hw,hv,qw,qv,cw,cv⟩ := cubic_solution hh hp
  refine ⟨fun z => W z (2*π),fun z => V z (2*π),qw _,qv _,?_⟩
  intro S compact δ hδ
  let D := fun z : Plane => displacement z.1 z.2
  let X := fun z : Plane => g.ray z.1 z.2
  let T := 2*π
  have cd : Continuous (Function.uncurry D) := by
    change Continuous (fun a : Plane × ℝ => displacement a.1.1 a.1.2 a.2)
    unfold displacement Linear.R Linear.Z Rotation.X Rotation.Y Rotation.u Rotation.v
    apply Continuous.prodMk <;> exact Continuous.div (by fun_prop) (by fun_prop)
      (fun a => (Control.strength a.2).ne')
  have init (z : Plane) : D z 0 = z := Prod.ext (Linear.start z.1 z.2).1 (Linear.start z.1 z.2).2
  obtain ⟨r,K,hr,reg⟩ := velocity_tube hh hp T
  have hs : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S, X z e 0 = e • D z 0 ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (X z e) (speed p t (X z e t)) t := by
    filter_upwards [compact_launch compact g.solution] with e he z hz
    rw [init]
    exact ⟨(he z hz).1,fun t ht => ((he z hz).2 t ht).1⟩
  have eq (z : Plane) : D z T = monodromy z := by
    norm_num [D,T,displacement,Linear.R,Linear.Z,monodromy]
  have est := SecondFlow.third_orbit_family (f := speed p) (D := D) (W := W) (V := V)
    (X := X) (T := T) compact hr K.coe_nonneg (fun t ht _ hu _ hv => (reg t ht).1.norm_sub_le hu hv)
    hs (fun ε he => compact_launch compact (g.small hh hp ε he))
    (fun z _ t _ => first_solution hh hp z.1 z.2 t)
    (fun z _ => (hw z).1) (fun z _ t _ => (hw z).2 t)
    (fun z _ => (hv z).1) (fun z _ t _ => (hv z).2 t)
    cd.continuousOn cw.continuousOn cv.continuousOn
    (fun ε he => by
      have trial := SecondFlow.third_trial_family (f := speed p)
        (compact.prod (isCompact_Icc (a := -T) (b := T))) continuous_snd
        (fun a _ => speed_three hh hp a.2) (fun a _ => velocity_zero hp a.2) cd cw cv ε he
      filter_upwards [trial] with e he' z hz t ht
      exact he' (z,t) ⟨hz,ht⟩) δ hδ
  filter_upwards [est] with e he z hz
  rw [← eq]
  exact he z hz T ⟨neg_le_self (by unfold T; positivity),le_rfl⟩

end PlasmaLean.Circular.Construction.Flow
