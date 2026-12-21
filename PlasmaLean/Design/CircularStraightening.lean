/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCoordinateChange

/-! # Coordinate corrections for the full-turn map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly}

def turn (g : Flow p (2*π)) (z : Plane) (e : ℝ) := g.ray z.1 z.2 e (2*π)

/-- A quadratic and cubic coordinate change with residual C at degree three.
The cubic correction need only be continuous and homogeneous. -/
def Normalizes (g : Flow p (2*π)) (Q H C : Plane → Plane) : Prop :=
  QuadraticMap Q ∧ Continuous H ∧ (∀ (e : ℝ) z, H (e • z) = e^3 • H z) ∧
  ∀ z : Plane, Tendsto (fun e => (e^3)⁻¹ • (g.turn z e + Q (g.turn z e) + H (g.turn z e) -
    monodromy (e • z + Q (e • z) + H (e • z)))) (𝓝[≠] 0) (𝓝 (C z))

def ZeroMean (g : Flow p (2*π)) (A B : ℝ) : Prop :=
  ∃ Q H C, g.Normalizes Q H C ∧ Continuous C ∧ angularMean A B C = 0

theorem turn_limit (g : Flow p (2*π)) (z : Plane) :
    Tendsto (fun e => e⁻¹ • g.turn z e) (𝓝[≠] 0) (𝓝 (monodromy z)) := by
  have ht : 2*π ∈ Icc (-(2*π)) (2*π) := ⟨neg_le_self (by positivity),le_rfl⟩
  have h := (g.launch z.1 z.2 _ ht).tendsto_slope_zero
  simpa [turn,ray,g.zero _ ht,displacement,Linear.R,Linear.Z,monodromy,show (2:ℝ)-1=1 by norm_num] using h

private theorem turn_small (g : Flow p (2*π)) (z : Plane) :
    Tendsto (g.turn z) (𝓝[≠] 0) (𝓝 0) := by
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hi.smul (g.turn_limit z)
  rw [zero_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact smul_inv_smul₀ (show e ≠ 0 from he) _

private theorem quad_small (g : Flow p (2*π)) (f : Flow q (2*π))
    {Q : Plane → Plane} (hq : QuadraticMap Q) (z w : Plane)
    (hw : Tendsto (fun e => (e^3)⁻¹ • (f.turn z e - g.turn z e)) (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (fun e => (e^3)⁻¹ • (Q (f.turn z e) - Q (g.turn z e))) (𝓝[≠] 0) (𝓝 0) := by
  let F := fun a b d : Plane => (d.1*(a.1+b.1)) • Q (1,0) +
    (d.1*a.2+b.1*d.2) • (Q (1,1) - Q (1,0) - Q (0,1)) +
    (d.2*(a.2+b.2)) • Q (0,1)
  have c : Continuous (fun x : Plane × Plane × Plane => F x.1 x.2.1 x.2.2) := by
    unfold F; fun_prop
  have t := (c.tendsto (0,0,w)).comp ((f.turn_small z).prodMk_nhds ((g.turn_small z).prodMk_nhds hw))
  have e0 : F 0 0 w = 0 := by simp [F]
  rw [← e0]
  apply t.congr'
  filter_upwards with e
  dsimp only [Function.comp_apply,F]
  rw [hq (f.turn z e),hq (g.turn z e)]
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  module

theorem Normalizes.cubic {g : Flow p (2*π)} {f : Flow q (2*π)}
    {Q H J C D : Plane → Plane} (hg : g.Normalizes Q H C) (hf : f.Normalizes Q J D)
    (z w : Plane) (hw : Tendsto (fun e => (e^3)⁻¹ • (f.turn z e - g.turn z e))
      (𝓝[≠] 0) (𝓝 w)) :
    Tendsto (fun e => (e^3)⁻¹ • (f.turn z e - g.turn z e)) (𝓝[≠] 0)
      (𝓝 ((H-J) (monodromy z) - monodromy ((H-J) z) + (D-C) z)) := by
  have a := ((hg.2.1.tendsto _).comp (g.turn_limit z)).sub
    ((hf.2.1.tendsto _).comp (f.turn_limit z))
  have t := ((a.sub (tendsto_const_nhds (x := monodromy (H z) - monodromy (J z)))).add
    ((hf.2.2.2 z).sub (hg.2.2.2 z))).sub (quad_small g f hg.1 z w hw)
  have sub (u v : Plane) : monodromy (u-v) = monodromy u - monodromy v := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ v,monodromy_add,monodromy_smul,neg_one_smul,sub_eq_add_neg]
  simp only [Pi.sub_apply,sub,sub_zero] at t ⊢
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  change e ≠ 0 at he
  simp only [Function.comp_apply,hg.2.2.1,hf.2.2.1,monodromy_add,monodromy_smul,
    smul_sub,smul_add,inv_smul_smul₀ (pow_ne_zero 3 he),inv_pow]
  abel

end PlasmaLean.Circular.Construction.Flow
