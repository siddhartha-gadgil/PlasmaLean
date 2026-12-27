/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphAugmented

/-! # Existence and smooth dependence of an entire modal flight family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q M N : ℝ}

/-- Global existence for a prescribed smooth field, simultaneously over
every modal voltage. The bound on the electric force may grow with the voltage. -/
theorem modal_flow (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (b : ∀ x, ‖B x‖ ≤ M) (e : ∀ x, ‖fderiv ℝ ψ x‖ ≤ N)
    (pm : 0 < m) (q : ℝ) :
    ∃ F : ModalFlow B ψ m q, ∀ z y t,
      HasDerivAt (fun u => F.run z u y) (force B ψ (q/m) z (F.run z t y)) t := by
  have hf := augmented_smooth c s (q/m)
  obtain ⟨φ,start,ode,_⟩ := GlobalODE.flow hf (augmented_growth b e (q/m))
  have d := joint_differentiable hf start ode
  have const (z : V) (y : PhasePoint) (t : ℝ) : (φ t (z,y)).1 = z := by
    have a (u : ℝ) : HasDerivAt (fun r => (φ r (z,y)).1) 0 u := (ode (z,y) u).fst
    simpa only [start] using is_const_of_deriv_eq_zero (fun u => (a u).differentiableAt)
      (fun u => (a u).deriv) t 0
  let run := fun z t y => (φ t (z,y)).2
  have o (z : V) (y : PhasePoint) (t : ℝ) :
      HasDerivAt (fun r => run z r y) (force B ψ (q/m) z (run z t y)) t := by
    have a : HasDerivAt (fun r => run z r y)
        (force B ψ (q/m) (φ t (z,y)).1 (run z t y)) t := (ode (z,y) t).snd
    rwa [const] at a
  have path (z : V) (y : PhasePoint) (h : ℝ) :
      Driven B ψ z m q (fun t => (run z t y).1) (fun t => (run z t y).2) h :=
    ⟨pm,fun t _ => (o z y t).fst,fun t _ => (o z y t).snd⟩

  have inv (z : V) (t : ℝ) (y : PhasePoint) : run z (-t) (run z t y) = y := by
    let x := (z,y)
    have a (r : ℝ) : HasDerivAt (fun u => φ (u+t) x)
        (augmented B ψ (q/m) (φ (r+t) x)) r :=
      HasDerivAt.comp_add_const r t (ode x (r+t))
    have i := GlobalODE.unique hf (ode (φ t x)) a (by simp [start])
    have h : φ (-t) (φ t x) = x := by simpa [start] using congrFun i (-t)
    have g : (z,run z t y) = φ t x := Prod.ext (const z y t).symm rfl
    change (φ (-t) (z,run z t y)).2 = y
    rw [g,h]
  refine ⟨⟨run,fun z y => by simp [run,start],path,?_,?_,inv⟩,o⟩
  · exact (d.continuous.comp (continuous_snd.fst.prodMk
      (continuous_fst.prodMk continuous_snd.snd))).snd
  · intro z
    exact (d.comp (differentiable_fst.prodMk
      ((differentiable_const z).prodMk differentiable_snd))).snd
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
