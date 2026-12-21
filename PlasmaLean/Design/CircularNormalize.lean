/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularNonlinear
public import PlasmaLean.Design.CircularQuadraticInverse

/-! # Existence of a quadratic normalization of the turn map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Filter
open scoped Topology

private theorem expansion {Q : Plane → Plane} (hq : QuadraticMap Q) (e : ℝ) (a b : Plane) :
    Q (e • a + e^2 • b) = e^2 • Q a + e^3 • (Q (a+b) - Q a - Q b) + e^4 • Q b := by
  rw [hq (e • a + e^2 • b),hq (a+b),hq a,hq b]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

theorem quadratic_residual {Q : Plane → Plane} (hq : QuadraticMap Q)
    (z w : Plane) (heq : monodromy (Q z) - Q (monodromy z) = w)
    (e : ℝ) (he : e ≠ 0) (u r : Plane)
    (hr : r = (e^3)⁻¹ • (u - e • monodromy z - e^2 • w)) :
    (e^3)⁻¹ • (u + Q u - monodromy (e • z + Q (e • z))) =
      r + (Q (monodromy z + (w + e • r)) - Q (monodromy z) - Q (w + e • r)) +
        e • Q (w + e • r) := by
  have h : e^3 • r = u - e • monodromy z - e^2 • w := by
    rw [hr,smul_inv_smul₀ (pow_ne_zero 3 he)]
  have hu : u = e • monodromy z + e^2 • (w + e • r) := by
    rw [smul_add,smul_smul,← pow_succ,h]
    abel_nf
  rw [hu,expansion hq,quadratic_smul hq,monodromy_add,monodromy_smul,monodromy_smul,
    sub_eq_iff_eq_add.mp heq]
  apply (smul_right_injective Plane (pow_ne_zero 3 he))
  dsimp only
  rw [smul_inv_smul₀ (pow_ne_zero 3 he)]
  module

/-- The quadratic homological solution removes the entire second-order
term. The cubic residual acquires the polarized cross term of Q. -/
theorem normalize_formula {p : Poly} (g : Flow p (2*π)) {W V : Plane → Plane}
    (hw : QuadraticMap W)
    (h : ∀ z : Plane, Tendsto (fun e =>
      (e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z)) (𝓝[≠] 0) (𝓝 (V z))) :
    ∃ Q, g.Normalizes Q 0
      (fun z => V z + (Q (monodromy z + W z) - Q (monodromy z) - Q (W z))) := by
  obtain ⟨Q,hq,heq⟩ := quadratic_inverse hw
  have cq := quadratic_cont hq
  refine ⟨Q,hq,continuous_zero,by simp,?_⟩
  intro z
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have d := (hi.smul (h z)).const_add (W z)
  rw [zero_smul,add_zero] at d
  have qd := (cq.tendsto _).comp d
  have cross := (((cq.tendsto _).comp (d.const_add (monodromy z))).sub_const
    (Q (monodromy z))).sub qd
  have t := ((h z).add cross).add (hi.smul qd)
  rw [zero_smul,add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [Pi.zero_apply,add_zero]
  exact (quadratic_residual hq z (W z) (heq z) e he (g.turn z e) _ rfl).symm

theorem normalize {p : Poly} (g : Flow p (2*π)) {W V : Plane → Plane}
    (hw : QuadraticMap W) (cv : Continuous V)
    (h : ∀ z : Plane, Tendsto (fun e =>
      (e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z)) (𝓝[≠] 0) (𝓝 (V z))) :
    ∃ Q C, g.Normalizes Q 0 C ∧ Continuous C := by
  obtain ⟨Q,hq⟩ := g.normalize_formula hw h
  have cq := quadratic_cont hq.1
  have cw := quadratic_cont hw
  have cm : Continuous monodromy := by
    unfold monodromy X Y Rotation.u Rotation.v
    fun_prop
  exact ⟨Q,_,hq,by fun_prop⟩

end PlasmaLean.Circular.Construction.Flow
