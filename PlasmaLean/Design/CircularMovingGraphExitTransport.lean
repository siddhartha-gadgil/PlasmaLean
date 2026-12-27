/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphCharged

/-! # Transport of integrals to survivors and first-exit chart coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}

def exitWeight (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ) (p : PhasePoint) :=
  J (p.1 0,p.1 1) * ⟪N (p.1 0,p.1 1),p.2⟫

namespace ModalFlow

variable (F : ModalFlow B ψ m q) (z : V)

theorem exit_weight (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    {p : PhasePoint} (hp : p ∈ F.exitPiece z U K A h) :
    |(fderiv ℝ (F.fromWall z K) p).det| = exitWeight N J p := by
  obtain ⟨σ,e,or⟩ := a.orientation _ hp.1
  rw [F.fromWall_det c s z w.dk p,abs_neg,or,real_inner_smul_left,abs_mul,e,
    abs_of_nonneg (a.outgoing hp)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed Bochner integral version of the first-exit formula. -/
theorem exit_transport (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    {g r : PhasePoint → E} (ig : IntegrableOn g (F.lost z U h) phaseVolume)
    (agree : ∀ p ∈ F.exitPiece z U K A h, g (F.fromWall z K p) = r p) :
    IntegrableOn (fun p => exitWeight N J p • r p) (F.exitPiece z U K A h) phaseVolume ∧
    (∫ x in F.lost z U h, g x ∂phaseVolume) =
       ∫ p in F.exitPiece z U K A h, exitWeight N J p • r p ∂phaseVolume := by
  have ms := F.exit_measurable z w h
  have inj := (F.exit_first z w h).inj
  have dr := fun p (_ : p ∈ F.exitPiece z U K A h) =>
    (F.fromWall_diff z w.dk p).hasFDerivAt.hasFDerivWithinAt (s := F.exitPiece z U K A h)
  have eq : EqOn (fun p => |(fderiv ℝ (F.fromWall z K) p).det| • g (F.fromWall z K p))
      (fun p => exitWeight N J p • r p) (F.exitPiece z U K A h) := by
    intro p hp
    dsimp only
    rw [F.exit_weight z a c s hp,agree p hp]
  rw [← F.exit_image z w h] at ig ⊢
  constructor
  · have i := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      phaseVolume ms dr inj g).mp ig
    exact i.congr_fun eq ms
  · rw [integral_image_eq_integral_abs_det_fderiv_smul phaseVolume ms dr inj g]
    exact setIntegral_congr_fun ms eq

end ModalFlow
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
