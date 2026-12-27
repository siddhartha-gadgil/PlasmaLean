/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildParam

/-! # Continuity of the kinetic solution operator in the physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

open MaxwellGroup (Window)
variable {H : Type*} [TopologicalSpace H]
  {V : H → ℝ → ℝ → X →ₗᵢ[ℝ] X} {G : H → ℝ → X → X} {z : H → ℝ → X}

def Joint (V : H → ℝ → ℝ → X →ₗᵢ[ℝ] X) (T : ℝ) :=
  Continuous (fun w : H × Window T × Window T × X =>
    V w.1 w.2.1.val w.2.2.1.val w.2.2.2)

theorem Joint.carry (d : Joint V T) (ρ : ℝ) :
    Continuous (fun w : H × Window T × Window T × X =>
      Mild.carry (V w.1) ρ w.2.1.val w.2.2.1.val w.2.2.2) :=
  (show Continuous (fun w : H × Window T × Window T × X =>
    WaveZone.survival ρ w.2.2.1.val w.2.1.val) by
      unfold WaveZone.survival; fun_prop).smul d

theorem Joint.moving (d : Joint V T) (p : 0 ≤ T) (ρ : ℝ)
    (j : Continuous (fun w : H × Window T × X => G w.1 w.2.1.val w.2.2)) :
    Continuous (fun w : H × Window T × X =>
      Mild.moving (V w.1) ρ (G w.1) w.2.1.val w.2.2) := by
  let o : Window T := ⟨0,le_rfl,p⟩
  have c := d.carry ρ
  have u : Continuous (fun w : H × Window T × X =>
      Mild.carry (V w.1) ρ 0 w.2.1.val w.2.2) :=
    c.comp (continuous_fst.prodMk ((continuous_const (y := o)).prodMk continuous_snd))
  have m := j.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk u))
  exact c.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_const (y := o)).prodMk m)))

theorem Joint.restore (d : Joint V T) (p : 0 ≤ T) (ρ : ℝ)
    (f : H → C(Window T,X)) (c : Continuous f) :
    Continuous (fun w : H × Window T =>
      Mild.carry (V w.1) ρ 0 w.2.val (f w.1 w.2)) := by
  let o : Window T := ⟨0,le_rfl,p⟩
  exact (d.carry ρ).comp (continuous_fst.prodMk ((continuous_const (y := o)).prodMk
    (continuous_snd.prodMk ((c.comp continuous_fst).eval continuous_snd))))

variable [CompleteSpace X]

theorem continuous_tracks (g : ∀ h, Gain (G h) K T) (b : ∀ h, Streaming (V h))
    (j : Continuous (fun w : H × Window T × X => G w.1 w.2.1.val w.2.2))
    (d : Joint V T) (p : 0 ≤ T) (e : ∀ h, Solves (V h) ρ (G h) x₀ T (z h)) :
    Continuous (fun h => track T (e h).cont) := by
  have paths := fun h => (e h).path (g h) (b h)
  have c := curves (fun h => (g h).moving (b h) ρ) (d.moving p ρ j) paths p
  have v := d.restore p ρ _ c
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply v.congr
  intro w
  exact ((b w.1).carry_chain ρ _ 0 _ _).trans ((b w.1).carry_unit ρ _ _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
