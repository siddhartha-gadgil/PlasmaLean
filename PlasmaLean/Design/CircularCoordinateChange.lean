/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMagneticObstruction

/-! # Second-order constraint for a cubic coordinate change -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Filter
open scoped Topology

/-- A homogeneous quadratic map on the launch plane in terms of three values. -/
def QuadraticMap (Q : Plane → Plane) : Prop :=
  ∀ z : Plane, Q z = z.1^2 • Q (1,0) +
    (z.1*z.2) • (Q (1,1) - Q (1,0) - Q (0,1)) + z.2^2 • Q (0,1)

theorem monodromy_add (x y : Plane) : monodromy (x+y) = monodromy x + monodromy y := by
  ext <;> simp [monodromy,X,Y,Rotation.u,Rotation.v] <;> ring

theorem monodromy_smul (e : ℝ) (x : Plane) : monodromy (e • x) = e • monodromy x := by
  ext <;> simp [monodromy,X,Y,Rotation.u,Rotation.v] <;> ring

theorem quadratic_cont {Q : Plane → Plane} (hq : QuadraticMap Q) : Continuous Q := by
  have h : Q = fun z : Plane => z.1^2 • Q (1,0) +
      (z.1*z.2) • (Q (1,1) - Q (1,0) - Q (0,1)) + z.2^2 • Q (0,1) := funext hq
  rw [h]
  fun_prop

theorem quadratic_smul {Q : Plane → Plane} (hq : QuadraticMap Q) (e : ℝ) (z : Plane) :
    Q (e • z) = e^2 • Q z := by
  rw [hq (e • z),hq z]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  module

/-- A coordinate change leaving a finite cubic residual
forces the untransformed second-order term to be a quadratic coboundary. -/
theorem coordinate_second {Q H : Plane → Plane} (hq : QuadraticMap Q) (ch : Continuous H)
    (hh : ∀ (e : ℝ) z, H (e • z) = e^3 • H z) (z : Plane) (R : ℝ → Plane)
    (hr : Tendsto (fun e => e⁻¹ • R e) (𝓝[≠] 0) (𝓝 (monodromy z)))
    {w : Plane} (hc : Tendsto (fun e => (e^3)⁻¹ • (R e + Q (R e) + H (R e) -
      monodromy (e • z + Q (e • z) + H (e • z)))) (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (fun e => (e^2)⁻¹ • (R e - e • monodromy z)) (𝓝[≠] 0)
      (𝓝 (monodromy (Q z) - Q (monodromy z))) := by
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hq' := ((quadratic_cont hq).tendsto _).comp hr
  have hh' := (ch.tendsto _).comp hr
  have hl := ((tendsto_const_nhds (x := monodromy (Q z))).sub hq').add
    (hi.smul ((hc.add (tendsto_const_nhds (x := monodromy (H z)))).sub hh'))
  rw [zero_smul,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change e ≠ 0 at he
  simp only [Function.comp_apply,quadratic_smul hq,hh,monodromy_add,monodromy_smul,inv_pow]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring

end PlasmaLean.Circular.Construction.Flow
