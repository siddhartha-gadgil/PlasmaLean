/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVariationalEquilibrium

/-! # The normal jump multiplier is bounded whenever it preserves the row space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace
open Newton





variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem row_multiplier (r : AnglePoint → Y →L[ℝ] ℝ)
    (faith : ∀ y, (∀ q, r q y = 0) → y = 0) (m : Label)
    (pres : ∀ y, ∃ z, ∀ q, r q z = m q * r q y) :
    ∃ T : Y →L[ℝ] Y, ∀ y q, r q (T y) = m q * r q y := by
  choose f hf using pres
  have ext (y z : Y) (e : ∀ q, r q y = r q z) : y = z := by
    apply sub_eq_zero.mp
    apply faith
    intro q
    rw [map_sub,e,sub_self]
  let T : Y →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun x y => ext _ _ fun q => by rw [map_add,hf,hf,hf,map_add,mul_add]
      map_smul' := fun a x => ext _ _ fun q => by
        simp only [hf,map_smul,RingHom.id_apply,smul_eq_mul]
        ring }
  have ht (x q) : r q (T x) = m q * r q x := hf x q
  have c : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u x y hx hy
    apply ext
    intro q
    rw [ht]
    apply tendsto_nhds_unique ((r q).continuous.continuousAt.tendsto.comp hy)
    simp only [Function.comp_def,ht]
    exact ((r q).continuous.continuousAt.tendsto.comp hx).const_mul (m q)
  exact ⟨⟨T,c⟩,ht⟩

theorem compact_shift (i : CurvedFace) (r : AnglePoint → Y →L[ℝ] ℝ)
    (faith : ∀ y, (∀ q, r q y = 0) → y = 0)
    (pres : ∀ y, ∃ z, ∀ q, r q z = i.jump q * r q y)
    (E : X →L[ℝ] Y) (compact : IsCompactOperator E) :
    ∃ M : X →L[ℝ] Y, IsCompactOperator M ∧
      ∀ x, (fun q => r q (M x)) = massShift i (fun q => r q (E x)) := by
  obtain ⟨T,hT⟩ := row_multiplier r faith i.jump pres
  let U := ContinuousLinearMap.id ℝ Y - T
  refine ⟨U.comp E,compact.clm_comp U,?_⟩
  intro x
  funext q
  change r q (E x - T (E x)) = (1 - i.jump q) * r q (E x)
  rw [map_sub,hT,sub_mul,one_mul]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
