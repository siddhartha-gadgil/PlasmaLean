/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFusion
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermalBudget
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryCell

/-! # Six physical reaction slots on a homogeneous packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric Real
open scoped RealInnerProductSpace ContDiff NNReal ENNReal
open Kernel Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}
    {P : Reaction.Parameters} {g : Space → ℝ}

open Rel.Transfer
namespace Inventory
variable (p : Inventory z)
theorem fusion_law (hc : P.c = c) (hq : P.q = 0.01) (ht : t ∈ Icc (0:ℝ) 10)
    (i : Fin 6) (i2 : i ≠ 2) (i3 : i ≠ 3) (cg : Continuous g) (sg : HasCompactSupport g) :
    (∫ x, rawLaw a.p P (p.cell t) (i,x) * g x) = N * speciesSource z i g t := by
  have h : Measurements z (p.cell t) t := p.test ht
  obtain ⟨fi,fe⟩ := fusion_test (z:=z) (p 0) (p 1) hc hq ht (p.slot t 0) (p.slot t 1) i cg sg
  have e (x : Space) : rawLaw a.p P (p.cell t) (i,x) * g x =
      Reaction.physical P (fun y => p.cell t (0,y)) (fun y => p.cell t (1,y)) (i,x) * g x -
        3 * (Reaction.place 4 Window.alphaGate (i,x) * p.cell t (i,x) * g x) := by
    simp only [rawLaw,h.gate ht,Reaction.place,i2,i3,
      ite_false,zero_mul,mul_zero,sub_zero,add_zero,one_mul]
    ring
  simp_rw [e]
  by_cases s : i = 4
  · subst i
    have ia : Integrable (fun x => Window.alphaGate x * p.cell t (4,x) * g x) := by
      have c := (Window.alphaGate_smooth.continuous.mul
        ((continuous_const (y:=N)).mul ((p 4).smooth_at t).continuous)).mul cg
      refine (c.integrable_of_hasCompactSupport sg.mul_left).congr ?_
      filter_upwards [p.slot t 4] with x hx
      rw [hx]
      rfl
    have ip : Integrable (fun x => 3 * (Reaction.place 4 Window.alphaGate (4,x) *
        p.cell t (4,x) * g x)) := by simpa [Reaction.place] using ia.const_mul (3:ℝ)
    rw [integral_sub fi ip,fe,integral_const_mul]
    simp only [Reaction.place,ite_true,h.alpha_test g cg.measurable]
    change N * z.birthTest (Function.uncurry (outAlpha a.θ)) g t -
      3 * (N * ∫ x, g x ∂z.helium t) = N * z.fastSource g t
    rw [Zone.fastSource]
    ring
  have a (x : Space) : Reaction.place 4 Window.alphaGate (i,x) = 0 := by simp [Reaction.place,s]
  simp only [a,zero_mul,mul_zero,sub_zero,fe]
  fin_cases i <;> first | rfl | contradiction

end Inventory
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
