/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularConstantPhase

/-! # Joint limits in the launch amplitude and direction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p (2*π)} {Q H C W V : Plane → Plane}

def Expansion (g : Flow p (2*π)) (W V : Plane → Plane) : Prop :=
  QuadraticMap W ∧ CubicMap V ∧ ∀ S : Set Plane, IsCompact S →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ z ∈ S,
    ‖(e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z) - V z‖ < δ

variable {ι : Type*} {l : Filter ι} {e : ι → ℝ} {Z : ι → Plane} {z : Plane}

private theorem raw (h : g.Expansion W V)
    (he : Tendsto e l (𝓝[≠] 0)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (e i^3)⁻¹ • (g.turn (Z i) (e i) - e i • monodromy (Z i) - e i^2 • W (Z i)))
      l (𝓝 (V z)) := by
  have ev := hz.eventually (Metric.closedBall_mem_nhds z (by norm_num : (0:ℝ)<1))
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hv := (h.2.1.cont.tendsto z).comp hz
  filter_upwards [ev,he.eventually (h.2.2 _ (isCompact_closedBall z 1) _ (half_pos hd)),
    (Metric.tendsto_nhds.mp hv _ (half_pos hd))] with i hi ht hu
  exact lt_of_le_of_lt (dist_triangle _ (V (Z i)) _) ((add_lt_add
    (by rw [dist_eq_norm]; exact ht _ hi) hu).trans_eq (add_halves δ))

private theorem quadratic_eq (h : g.Expansion W V) (n : g.Normalizes Q H C) (z : Plane) :
    monodromy (Q z) - Q (monodromy z) = W z := by
  have a := coordinate_second n.1 n.2.1 n.2.2.1 z _ (g.turn_limit z) (n.2.2.2 z)
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have b := (hi.smul (raw h (e := id) tendsto_id (tendsto_const_nhds (x := z)))).add_const (W z)
  rw [zero_smul,zero_add] at b
  refine tendsto_nhds_unique a (b.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with e he
  change e ≠ 0 at he
  dsimp only [id]
  rw [smul_smul,show e * (e^3)⁻¹ = (e^2)⁻¹ by field_simp,smul_sub,
    inv_smul_smul₀ (pow_ne_zero 2 he),sub_add_cancel]

private theorem cm : Continuous monodromy := by
  unfold monodromy X Y Rotation.u Rotation.v
  fun_prop

private theorem transformed (h : g.Expansion W V) (n : g.Normalizes Q H C)
    (he : Tendsto e l (𝓝[≠] 0)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (e i^3)⁻¹ • (chart Q H (g.turn (Z i) (e i)) - prediction Q H (Z i) (e i))) l
      (𝓝 (V z + (Q (monodromy z + W z) - Q (monodromy z) - Q (W z)) +
        (H (monodromy z) - monodromy (H z)))) := by
  have hi := he.mono_right nhdsWithin_le_nhds
  have cq := quadratic_cont n.1
  have w := ((quadratic_cont h.1).tendsto _).comp hz
  have m := (cm.tendsto _).comp hz
  have r := raw h he hz
  have d := w.add (hi.smul r)
  rw [zero_smul,add_zero] at d
  have qd := (cq.tendsto _).comp d
  have cross := (((cq.tendsto _).comp (m.add d)).sub ((cq.tendsto _).comp m)).sub qd
  have t := (r.add cross).add (hi.smul qd)
  rw [zero_smul,add_zero] at t
  have a : Tendsto (fun i => (e i)⁻¹ • g.turn (Z i) (e i)) l (𝓝 (monodromy z)) := by
    have b := m.add (hi.smul d)
    rw [zero_smul,add_zero] at b
    apply b.congr'
    filter_upwards [he.eventually self_mem_nhdsWithin] with i hn
    change e i ≠ 0 at hn
    simp only [Function.comp_apply,smul_add,smul_smul,
      show e i*(e i*(e i^3)⁻¹) = (e i)⁻¹ by field_simp]
    simp only [smul_sub,inv_smul_smul₀ hn,smul_smul,
      show (e i)⁻¹*e i^2 = e i by field_simp]
    abel
  have j := ((n.2.1.tendsto _).comp a).sub ((cm.tendsto _).comp ((n.2.1.tendsto _).comp hz))
  apply (t.add j).congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hn
  change e i ≠ 0 at hn
  simp only [Function.comp_apply]
  rw [← quadratic_residual n.1 _ _ (quadratic_eq h n (Z i)) _ hn (g.turn (Z i) (e i)) _ rfl]
  simp only [chart,prediction,monodromy_add,n.2.2.1,monodromy_smul,smul_sub,smul_add,
    inv_smul_smul₀ (pow_ne_zero 3 hn),inv_pow]
  abel

theorem Normalizes.joint (n : g.Normalizes Q H C) (h : g.Expansion W V)
    (he : Tendsto e l (𝓝[≠] 0)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (e i^3)⁻¹ • (chart Q H (g.turn (Z i) (e i)) - prediction Q H (Z i) (e i))) l
      (𝓝 (C z)) := by
  have eq := tendsto_nhds_unique (n.2.2.2 z)
    (transformed h n (e := id) tendsto_id (tendsto_const_nhds (x := z)))
  rw [eq]
  exact transformed h n he hz

end PlasmaLean.Circular.Construction.Flow
