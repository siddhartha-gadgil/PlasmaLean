/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphGasFlight

/-! # Finite-prefix mass and entropy accounting on one and the same mesh -/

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

namespace GasFlight

variable {f : GasState U T b₀ M} (u : GasFlight B ψ U K A N J h T b₀ M Q f)

def loss (i : ι) := ∫ p in (u.flow i).exitPiece u.voltage U K A h,
  exitWeight N J p * f.val i ((u.flow i).fromWall u.voltage K p) ∂phaseVolume

def output := ∑ i, (u.flow i).outgoing u.voltage U K A N J T (b₀ i) h (f.val i)

theorem number (a : w.Outward N J) (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ)
    (ph : 0 ≤ h) (i : ι) : gasMass U (u.gas.val i) + u.loss i = gasMass U (f.val i) := by
  unfold gasMass loss
  rw [u.exactGas i,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    (u.flow i).survivors_support u.voltage (f.val i) ph (U := U) (x := x) hx)]
  exact ((u.flow i).mass_split u.voltage a c s ph (f.property i).mass).2.2

theorem loss_nonneg (a : w.Outward N J) (i : ι) : 0 ≤ u.loss i := by
  apply setIntegral_nonneg ((u.flow i).exit_measurable u.voltage w h)
  intro p hp
  obtain ⟨_,e,_⟩ := a.orientation _ hp.1
  exact mul_nonneg (mul_nonneg (e ▸ abs_nonneg _) (a.outgoing hp)) ((f.property i).nonneg _)

end GasFlight

/-- Construct an unbounded sequence of steps. All prefix inequalities
hold on the same sequence for the supplied velocity kernels. -/
theorem gas_mesh (a : w.Outward N J) (wall : GrazingWall U)
    (c : ContDiff ℝ 1 B) (bc : HasCompactSupport B)
    (s : ContDiff ℝ 2 ψ) (cp : HasCompactSupport ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0)
    (ph : 0 ≤ h) (pt : 0 < T) (pm : ∀ i, 0 < M i)
    (k : ℕ → VelocityUpdate ψ U T b₀ M Q) (f : GasState U T b₀ M) :
    ∃ (x : ℕ → GasState U T b₀ M) (u : ∀ n, GasFlight B ψ U K A N J h T b₀ M Q (x n)),
      x 0 = f ∧ (∀ n, x (n+1) = (k n).apply (u n).gas) ∧
      (∀ n i, 0 ≤ (u n).loss i) ∧
      (∀ n i, gasMass U ((x n).val i) + ∑ j ∈ Finset.range n, (u j).loss i = gasMass U (f.val i)) ∧
      ∀ n, totalFree ψ U T b₀ M Q (x n).val +
        (∑ j ∈ Finset.range n, ((k j).drop (u j).gas + (u j).output)) ≤
          totalFree ψ U T b₀ M Q f.val := by
  let step (g : GasState U T b₀ M) :=
    Classical.choice (GasFlight.exists_flight a wall c bc s cp van ph pt pm Q g)
  let x : ℕ → GasState U T b₀ M :=
    Nat.rec f (fun n g => (k n).apply (step g).gas)
  let u (n : ℕ) := step (x n)
  have next (n : ℕ) : x (n+1) = (k n).apply (u n).gas := rfl
  refine ⟨x,u,rfl,next,fun n i => (u n).loss_nonneg a i,?_,?_⟩
  · intro n i
    induction n with
    | zero => simp [show x 0 = f from rfl]
    | succ n ih =>
      rw [next,(k n).mass,Finset.sum_range_succ]
      linarith only [ih,(u n).number a c s ph i]
  · intro n
    induction n with
    | zero => simp [show x 0 = f from rfl]
    | succ n ih =>
      rw [next,Finset.sum_range_succ]
      have b : totalFree ψ U T b₀ M Q (u n).gas.val + (u n).output =
          totalFree ψ U T b₀ M Q (x n).val := (u n).balance
      linarith only [ih,b,(k n).decrease (u n).gas]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
