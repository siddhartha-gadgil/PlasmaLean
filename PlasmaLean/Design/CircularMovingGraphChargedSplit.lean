/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphSurvivors

/-! # An absorbing step preserves total mass and the charged free energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


namespace ModalFlow

variable (F : ModalFlow B ψ m q) (z : V) {f : PhasePoint → ℝ}

theorem survivors_run (f : PhasePoint → ℝ) (U : Set Space) (h : ℝ) (x : PhasePoint) :
    F.survivors z U h f (F.run z h x) = (F.stays z U h).indicator f x := by
  simp only [survivors,Function.comp_apply,F.inverse]

theorem survivors_support (f : PhasePoint → ℝ) (ph : 0 ≤ h)
    {x : PhasePoint} (hx : x.1 ∉ U) : F.survivors z U h f x = 0 := by
  apply indicator_of_notMem
  intro hx'
  have hit := hx' h (right_mem_Icc.mpr ph)
  have e : F.run z h (F.run z (-h) x) = x := by simpa using F.inverse z (-h) x
  rw [e] at hit
  exact hx hit

theorem mass_split (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (ph : 0 ≤ h) (i : IntegrableOn f (launch U) phaseVolume) :
    Integrable (F.survivors z U h f) phaseVolume ∧
    IntegrableOn (fun p => exitWeight N J p * f (F.fromWall z K p))
      (F.exitPiece z U K A h) phaseVolume ∧
    (∫ x, F.survivors z U h f x ∂phaseVolume) +
        (∫ p in F.exitPiece z U K A h, exitWeight N J p * f (F.fromWall z K p) ∂phaseVolume) =
          ∫ x in launch U, f x ∂phaseVolume :=
  F.split_transport (u := fun p => f (F.fromWall z K p)) z a c s ph i
    (F.survivors_run z f U h) (fun _ _ => rfl)

def wallThermal (K : ℝ × ℝ → Space) (N : ℝ × ℝ → Space)
    (J : ℝ × ℝ → ℝ) (T b : ℝ) (f : PhasePoint → ℝ) (p : PhasePoint) :=
  exitWeight N J p * thermal T b m (f (F.fromWall z K p)) p.2

/-- No electric flux term appears at the grounded boundary. -/
theorem charged_split (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0) (ph : 0 ≤ h) (pt : 0 < T) (pb : 0 < b)
    (pf : ∀ x, 0 ≤ f x)
    (i : IntegrableOn (fun x => charged ψ z T b m q (f x) x) (launch U) phaseVolume) :
    Integrable (fun x => charged ψ z T b m q (F.survivors z U h f x) x) phaseVolume ∧
    IntegrableOn (F.wallThermal z K N J T b f) (F.exitPiece z U K A h) phaseVolume ∧
    (∫ x, charged ψ z T b m q (F.survivors z U h f x) x ∂phaseVolume) +
        (∫ p in F.exitPiece z U K A h, F.wallThermal z K N J T b f p ∂phaseVolume) =
          ∫ x in launch U, charged ψ z T b m q (f x) x ∂phaseVolume := by
  refine F.split_transport (u := fun p => thermal T b m (f (F.fromWall z K p)) p.2)
    (r := fun x => charged ψ z T b m q (F.survivors z U h f x) x)
    z a c s ph i ?_ (fun p hp => F.charged_exit z w (s.differentiable (by norm_num))
      van pt pb (pf _) hp)
  intro x
  rw [F.survivors_run]
  by_cases ok : x ∈ F.stays z U h
  · rw [indicator_of_mem ok,indicator_of_mem ok]
    exact F.charged_const z (s.differentiable (by norm_num)) pt pb (pf x) x ph
  rw [indicator_of_notMem ok,indicator_of_notMem ok,charged_zero]

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
