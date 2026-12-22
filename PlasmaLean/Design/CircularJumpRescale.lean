/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpAngleConstruction

/-! # Rescaling both jumps while retaining the same exterior witness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

open Stress PhaseData Metric MeasureTheory
open scoped Classical

private theorem weak_mul {U : Set Space} {B : Space → Space} (h : WeakSolenoidal U B)
    (a : ℝ) : WeakSolenoidal U (fun z => a • B z) := by
  intro ψ c k s
  obtain ⟨i,e⟩ := h ψ c k s
  simp only [map_smul,smul_eq_mul]
  exact ⟨i.const_mul _,by rw [integral_const_mul,e,mul_zero]⟩

private theorem weak_add {U : Set Space} {B C : Space → Space}
    (h : WeakSolenoidal U B) (g : WeakSolenoidal U C) :
    WeakSolenoidal U (fun z => B z + C z) := by
  intro ψ c k s
  obtain ⟨i,e⟩ := h ψ c k s
  obtain ⟨j,f⟩ := g ψ c k s
  simp only [map_add]
  exact ⟨i.add j,by rw [integral_add i j,e,f,add_zero]⟩

private theorem weak_const {R z S w : ℝ → ℝ → ℝ} {V U : Set Space}
    (d : StackDomains R z S w domain V U) (v : Space) :
    WeakSolenoidal (core S w ∪ U) (fun _ => v) := by
  have zero (x : Space) : fieldDiv (fun _ => v) x = 0 := by
    simp [fieldDiv,divOp]
  have a := weak_jump d.outer d.oo d.co (U := univ) (V := univ)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) (subset_univ _)
    (F := fun _ => v) (G := fun _ => v) contDiffOn_const contDiffOn_const
    (fun x _ => zero x) (fun x _ => zero x) (fun _ => ⟨0,by simp⟩)
  simp only [piecewise_same,union_univ] at a
  exact fun ψ c k _ => a ψ c k (subset_univ _)

private theorem scale_row (μ p k a : ℝ) (v b : Space) :
    row μ (a^2*p+k) v (a • b) = a^2 • row μ p v b + k • v := by
  simp only [Stress.row,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    smul_sub,smul_smul,div_eq_mul_inv]
  module

theorem angled_rescale {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {μ P Q H L l D x b : ℝ} (pl : 0 < L) (_pl' : 0 < l)
    (ei : l^2*(P-H) = L^2*(P-Q)) (eo : l^2*(H-D) = L^2*(Q-H))
    (s : AngledStack R z S w V (L • F) G L μ P H D x b) :
    AngledStack R z S w V (l • F) G l μ P Q H x b := by
  obtain ⟨δ,W,pd,d,vf,vg,vw,_,⟨t,r,pr,eq,tr,val⟩,gap,balance⟩ := s
  let a := l/L
  let k := P-a^2*P
  have scale (B : Space → Space) : a • (L • B) = l • B := by
    rw [smul_smul,div_mul_cancel₀ _ pl.ne']
  have vac {U : Set Space} {B : Space → Space} (v : VacuumField U (L • B)) :
      VacuumField U (l • B) := by rw [← scale]; exact v.smul a
  refine ⟨δ,W,pd,d,vac vf,vac vg,vac vw,?_,⟨t,r,pr,?_,tr,val⟩,gap,?_⟩
  · intro φ
    unfold meridional
    simp_rw [Pi.smul_apply,val]
    exact tr.period l φ
  · apply mul_left_cancel₀ (pow_ne_zero 2 pl.ne')
    linear_combination l^2 * eq + μ * eo
  have middle : Q = a^2*H+k := by
    unfold k a
    field_simp
    linarith
  have outer : H = a^2*D+k := by
    unfold k a
    field_simp
    linarith
  let B := (core R z).piecewise (L • F) ((core S w).piecewise (L • G) (L • W))
  let p := (core R z).piecewise (fun _ => P) ((core S w).piecewise (fun _ => H) (fun _ => D))
  have eb : (core R z).piecewise (l • F) ((core S w).piecewise (l • G) (l • W)) =
      fun u => a • B u := by
    funext u
    simp only [B,piecewise,Pi.smul_apply]
    split_ifs <;> rw [smul_smul,div_mul_cancel₀ _ pl.ne']
  have ep : (core R z).piecewise (fun _ => P) ((core S w).piecewise
      (fun _ => Q) (fun _ => H)) = fun u => a^2*p u + k := by
    funext u
    simp only [p,piecewise]
    split_ifs <;> first | exact middle | exact outer | unfold k; ring
  rw [eb,ep]
  refine ⟨weak_mul balance.1 a,?_⟩
  intro v
  simp only [scale_row]
  exact weak_add (weak_mul (balance.2 v) _) (weak_const d _)

end PlasmaLean.Circular.Construction.Flow.Persist
