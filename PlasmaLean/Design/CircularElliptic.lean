/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularPhase
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Continuous invariant scalars on the magnetic ellipse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation Control

/-- The two angular periods generate a dense subgroup. -/
theorem invariant_phase (F : ℝ → ℝ) (c : Continuous F)
    (a : Function.Periodic F (omega*(2*π))) (b : Function.Periodic F (2*π)) :
    ∀ α : ℝ, F α = F 0 := by
  let G : AddSubgroup ℝ := {
    carrier := {x | Function.Periodic F x}
    zero_mem' := by show Function.Periodic F 0; intro x; simp
    add_mem' := fun {_ _} h k => Function.Periodic.add_period h k
    neg_mem' := fun {_} h => Function.Periodic.neg h }
  have hd : Dense (AddSubgroup.closure {omega*(2*π),2*π} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff,mul_div_cancel_right₀ _ (by positivity)]
    exact irrational_omega
  have h : AddSubgroup.closure {omega*(2*π),2*π} ≤ G := by
    rw [AddSubgroup.closure_le]
    exact Set.pair_subset_iff.mpr ⟨a,b⟩
  intro α
  apply closure_minimal (t := {x | F x = F 0}) _ (isClosed_eq c continuous_const) (hd α)
  intro x hx
  have p : Function.Periodic F x := h hx
  simpa using p 0

/-- Any continuous scalar preserved by monodromy is constant on its ellipse. -/
theorem invariant_ellipse (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (F : Plane → ℝ) (cf : Continuous F) (hf : ∀ z, F (monodromy z) = F z) :
    ∀ α : ℝ, F (ellipse A B α) = F (ellipse A B 0) := by
  apply invariant_phase (fun α => F (ellipse A B α))
  · unfold ellipse ellipseX ellipseY
    fun_prop
  · intro α
    dsimp only
    rw [← ellipse_shift A B α ha hb,hf]
  · intro α
    simp [ellipse,ellipseX,ellipseY]

private theorem commute_shift (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (C : Plane → Plane) (cc : Continuous C) (hc : ∀ z, C (monodromy z) = monodromy (C z))
    (φ : ℝ) :
    ∀ α : ℝ, pairing (ellipseX A (α+φ)) (ellipseY B (α+φ)) (C (ellipse A B α)) =
      pairing (ellipseX A (0+φ)) (ellipseY B (0+φ)) (C (ellipse A B 0)) := by
  let F := fun α => pairing (ellipseX A (α+φ)) (ellipseY B (α+φ)) (C (ellipse A B α))
  apply invariant_phase F
  · unfold F pairing ellipse ellipseX ellipseY X Y Rotation.u Rotation.v
    fun_prop
  · intro α
    unfold F
    rw [add_right_comm α,← ellipse_shift A B α ha hb,hc,monodromy_area]
    have u := ellipse_shift A B (α+φ) ha hb
    change _ = (monodromy (ellipse A B (α+φ))).2 * _ - (monodromy (ellipse A B (α+φ))).1 * _
    rw [u]
    rfl
  · intro α
    unfold F
    rw [add_right_comm α]
    simp [ellipse,ellipseX,ellipseY]

theorem commute_ellipse (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (C : Plane → Plane) (cc : Continuous C) (hc : ∀ z, C (monodromy z) = monodromy (C z)) :
    ∀ α : ℝ, pairing (ellipseX A α) (ellipseY B α) (C (ellipse A B α)) =
      pairing (ellipseX A 0) (ellipseY B 0) (C (ellipse A B 0)) := by
  simpa using commute_shift A B ha hb C cc hc 0

/-- The same invariance holds for the radial component, since the
ellipse-weighted dot product is a pairing after a quarter-turn. -/
theorem commute_ellipse_dot (A B : ℝ)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B)
    (C : Plane → Plane) (cc : Continuous C) (hc : ∀ z, C (monodromy z) = monodromy (C z)) :
    ∀ α : ℝ, ellipseDot A B (monodromy (ellipse A B α)) (C (ellipse A B α)) =
      ellipseDot A B (monodromy (ellipse A B 0)) (C (ellipse A B 0)) := by
  by_cases hA : A = 0
  · simp [ellipseDot,hA]
  by_cases hB : B = 0
  · simp [ellipseDot,hB]
  have eq (a : ℝ) (z : Plane) :
      ellipseDot A B (monodromy (ellipse A B a)) z =
        -pairing (ellipseX A (a+π/2)) (ellipseY B (a+π/2)) z := by
    change _ = -((monodromy (ellipse A B (a+π/2))).2 * z.1 -
      (monodromy (ellipse A B (a+π/2))).1 * z.2)
    rw [ellipse_shift A B _ ha hb,ellipse_shift A B _ ha hb,add_right_comm a (π/2)]
    simp only [ellipseDot,ellipse,ellipseX,ellipseY,sin_add_pi_div_two,cos_add_pi_div_two]
    field_simp
    ring
  intro α
  rw [eq,eq,commute_shift A B ha hb C cc hc (π/2) α]

end PlasmaLean.Circular.Construction.Flow
