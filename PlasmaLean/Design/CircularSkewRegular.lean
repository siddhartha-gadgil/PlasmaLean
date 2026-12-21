/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLineFlux

/-! # Regularity of a small perturbation of the magnetic two-form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace PhaseData



local notation "V" => Euclid3 × ℝ
local notation "Bil" => (Euclid3 × ℝ) →L[ℝ] (Euclid3 × ℝ) →L[ℝ] ℝ

def skew (B : Euclid3) (K : Bil) (ε : ℝ) (v w : V) : ℝ :=
  triple B v.1 w.1 + ε*(K v w-K w v)

def skewAxis (i : Fin 3) : V := (coordVec i,0)
def skewVertical : V := (0,1)
def skewEntry (K : Bil) (v w : V) := K v w - K w v

/-- The Pfaffian up to orientation and a factor of the small parameter. -/
def skewFactor (B : Euclid3) (K : Bil) (ε : ℝ) : ℝ :=
  (B 0 + ε*skewEntry K (skewAxis 1) (skewAxis 2))*skewEntry K skewVertical (skewAxis 0) +
  (B 1 + ε*skewEntry K (skewAxis 2) (skewAxis 0))*skewEntry K skewVertical (skewAxis 1) +
  (B 2 + ε*skewEntry K (skewAxis 0) (skewAxis 1))*skewEntry K skewVertical (skewAxis 2)

theorem skewFactor_zero (B : Euclid3) (K : Bil) :
    skewFactor B K 0 = K (0,1) (B,0)-K (B,0) (0,1) := by
  have e : ((B,0) : V) = B 0 • skewAxis 0 + B 1 • skewAxis 1 + B 2 • skewAxis 2 := by
    ext i
    · fin_cases i <;> simp [skewAxis,coordVec]
    · simp [skewAxis]
  rw [e]
  simp only [skewFactor,skewEntry,skewVertical,zero_mul,add_zero,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

theorem skewFactor_continuousAt {X : Type*} [TopologicalSpace X] {x : X}
    {B : X → Euclid3} {K : X → Bil} {e : X → ℝ}
    (cb : ContinuousAt B x) (ck : ContinuousAt K x) (ce : ContinuousAt e x) :
    ContinuousAt (fun y => skewFactor (B y) (K y) (e y)) x := by
  have c (v w : V) : ContinuousAt (fun y => skewEntry (K y) v w) x :=
    ((ck.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
      ((ck.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have b (i : Fin 3) : ContinuousAt (fun y => B y i) x :=
    (EuclideanSpace.proj i).continuous.continuousAt.comp cb
  have part (i j k : Fin 3) := ((b i).add (ce.mul (c (skewAxis j) (skewAxis k)))).mul
    (c skewVertical (skewAxis i))
  exact ((part 0 1 2).add (part 1 2 0)).add (part 2 0 1)

private theorem pfaffian {a b c d e f x y z t : ℝ}
    (h : a*d+b*e+c*f ≠ 0)
    (h₀ : c*y-b*z+d*t = 0) (h₁ : a*z-c*x+e*t = 0)
    (h₂ : b*x-a*y+f*t = 0) (h₃ : d*x+e*y+f*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ h
  · linear_combination -f*h₁ + e*h₂ + a*h₃
  · linear_combination -d*h₂ + f*h₀ + b*h₃
  · linear_combination -e*h₀ + d*h₁ + c*h₃
  · linear_combination a*h₀ + b*h₁ + c*h₂

private theorem skew_kernel {B : Euclid3} {K : Bil} {ε : ℝ} {v : V}
    (he : ε ≠ 0) (hn : skewFactor B K ε ≠ 0) (eq : ∀ w, skew B K ε v w = 0) : v = 0 := by
  have decomp : v = v.1 0 • skewAxis 0 + v.1 1 • skewAxis 1 +
      v.1 2 • skewAxis 2 + v.2 • skewVertical := by
    ext i
    · fin_cases i <;> simp [skewAxis,skewVertical,coordVec]
    · simp [skewAxis,skewVertical]
  have expand (w : V) :
      skew B K ε v w = triple B v.1 w.1 + ε*(v.1 0*skewEntry K (skewAxis 0) w +
        v.1 1*skewEntry K (skewAxis 1) w + v.1 2*skewEntry K (skewAxis 2) w +
        v.2*skewEntry K skewVertical w) := by
    unfold skew
    congr 2
    conv_lhs =>
      rw [decomp]
    simp only [skewEntry,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have zero (w : V) := (expand w).symm.trans (eq w)
  unfold skewFactor at hn
  have h : v.1 0 = 0 ∧ v.1 1 = 0 ∧ v.1 2 = 0 ∧ ε * -v.2 = 0 := by
    apply pfaffian hn
    · have h := zero (skewAxis 0)
      simp [triple,skewAxis,coordVec,skewEntry] at h ⊢
      linear_combination -h
    · have h := zero (skewAxis 1)
      simp [triple,skewAxis,coordVec,skewEntry] at h ⊢
      linear_combination -h
    · have h := zero (skewAxis 2)
      simp [triple,skewAxis,coordVec,skewEntry] at h ⊢
      linear_combination -h
    · have h := zero skewVertical
      simp [triple,skewVertical,skewEntry] at h ⊢
      linear_combination -(h.resolve_left he)
  have ht := neg_eq_zero.mp ((mul_eq_zero.mp h.2.2.2).resolve_left he)
  rw [decomp,h.1,h.2.1,h.2.2.1,ht]
  simp

theorem skew_unique {B : Euclid3} {K : Bil} {ε : ℝ} {v v' : V}
    (he : ε ≠ 0) (hn : skewFactor B K ε ≠ 0)
    (eq : ∀ w, skew B K ε v w = skew B K ε v' w) : v = v' := by
  apply sub_eq_zero.mp
  apply skew_kernel he hn
  intro w
  have h := eq w
  simp only [skew,triple,Prod.fst_sub,PiLp.sub_apply,map_sub,sub_apply] at h ⊢
  linear_combination h

end PhaseData
end PlasmaLean.Circular.Construction.Flow
