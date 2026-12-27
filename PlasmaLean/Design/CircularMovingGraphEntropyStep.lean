/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphMomentResponse
public import PlasmaLean.Design.CircularMovingGraphModalFlow

/-! # Free energy accounting for a self-consistent absorbing step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


variable {ι : Type} [Fintype ι] {M Q b₀ : ι → ℝ}
  {f : ι → PhasePoint → ℝ} {R C D : ℝ}

def totalMoment (ψ : Space → V) (U : Set Space) (Q : ι → ℝ)
    (f : ι → PhasePoint → ℝ) := ∑ i, chargeMoment ψ U (Q i) (f i)

def totalFree (ψ : Space → V) (U : Set Space) (T : ℝ) (b₀ M Q : ι → ℝ)
    (f : ι → PhasePoint → ℝ) :=
  (∑ i, free T (b₀ i) (M i) U (f i)) + fieldEnergy (totalMoment ψ U Q f)

/-- All species see the same voltage. The outgoing integral uses the same
mass, temperature and reference as in the interior, with the outward normal
speed and the area element included in the measure. -/
theorem entropy_step (a : w.Outward N J) (wall : GrazingWall U)
    (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (bB : ∀ x, ‖B x‖ ≤ C) (e : ∀ x, ‖fderiv ℝ ψ x‖ ≤ D)
    (van : ∀ y ∈ frontier U, ψ y = 0) (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R)
    (ph : 0 ≤ h) (pt : 0 < T) (pm : ∀ i, 0 < M i) (Q : ι → ℝ)
    (data : ∀ i, FiniteGas U T (b₀ i) (M i) (f i)) :
    ∃ (F : ∀ i, ModalFlow B ψ (M i) (Q i)) (z : V),
      let g := fun i => (F i).survivors z U h (f i)
      z = center (totalMoment ψ U Q f) (totalMoment ψ U Q g) ∧
      (∀ i, FiniteGas U T (b₀ i) (M i) (g i)) ∧
      (∀ i, IntegrableOn ((F i).wallThermal z K N J T (b₀ i) (f i))
        ((F i).exitPiece z U K A h) phaseVolume) ∧
      totalFree ψ U T b₀ M Q g +
        (∑ i, (F i).outgoing z U K A N J T (b₀ i) h (f i)) =
          totalFree ψ U T b₀ M Q f := by
  choose F _ using fun i => modal_flow c s bB e (pm i) (Q i)
  let G (z : V) (i : ι) := (F i).survivors z U h (f i)
  let response (z : V) := totalMoment ψ U Q (G z)
  have d (i : ι) := (F i).moment_response w.op wall c s van bd ph (data i).mass

  have cr : Continuous response :=
    continuous_finsetSum _ (fun i _ => (d i).1)
  have br (z : V) : ‖response z‖ ≤
      ∑ i, ∫ x in launch U, ‖f i x * Q i‖ * |R| ∂phaseVolume :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (d i).2 z)
  obtain ⟨z,hz,_,work⟩ := modal_fixed (totalMoment ψ U Q f) response cr br
  have v (i : ι) := (F i).free_split z a c s van bd ph pt (data i)
  refine ⟨F,z,hz,fun i => (v i).1,fun i => (v i).2.1,?_⟩
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (v i).2.2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← inner_sum,
    Finset.sum_sub_distrib] at hs
  unfold totalFree
  rw [add_right_comm,hs,add_assoc]
  exact congrArg (_ + ·) work
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
