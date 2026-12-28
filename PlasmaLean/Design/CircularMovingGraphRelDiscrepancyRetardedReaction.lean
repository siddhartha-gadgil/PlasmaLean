/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedCropped

/-! # Uniform signed reaction price with an enlarged output window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Change Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer
variable (c : Coordinates) {t S T R L C e M P D Z : ℝ} {A : Set Space}
    {angle : Fin 6 → ℝ → ℝ} {l r₀ : Seed (charges e)}
    {d : Calibrated} {par : Parameters} {H : ℝ → Space}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : LineSlots} {g G : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}

theorem plain_extend {V : Slots ℝ} (l : L ≤ R)
    (h : ∀ i y, y.2 ∉ closedBall (0:Space) L → V i y = 0) (x : Spacetime) :
    plain V L x = plain V R x := by
  apply Finset.sum_congr rfl
  intro i _
  have e (r : ℝ) (k : L ≤ r) : (∫ p in closedBall (0:Space) r, |V i (x,p)|) =
      ∫ p, |V i (x,p)| := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [h i (x,p) (fun m => hp (closedBall_subset_closedBall k m)),abs_zero]
  exact (e L le_rfl).trans (e R l).symm

theorem reaction_price (s : Sensors) (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K ≥ 0, ∀ {S C : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
        {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
        {g G : SpaceSlots} {t R : ℝ} {A : Set Space},
      Sample τ f S L C a s par F z g → Law S L s par d (cropped L g) G →
      t ≤ T → t ≤ S → L ≤ R →
      ∀ᵐ x ∂region t A, plain (slots G - slots (c.source Q)) R x ≤
        K * plain (slots (cropped L g) - slots (c.phase r)) R x := by
  obtain ⟨K,p,h⟩ := reaction_pointwise c r s src
  refine ⟨K,p,?_⟩
  intro S C τ f a F z g G t R A w law lt ls lr
  have off (i x y) (n : y ∉ closedBall (0:Space) L) : cropped L g i x y = 0 :=
    indicator_of_notMem n _
  have sub (i : Fin 6) (y : XP) (n : y.2 ∉ closedBall (0:Space) L) :
      (slots (cropped L g) - slots (c.phase r)) i y = 0 :=
    sub_eq_zero.mpr ((off i y.1 y.2 n).trans (c.phase_off r i y.1 y.2 n).symm)
  filter_upwards [cylinder_ae h lt,cylinder_ae law.packed ls,cylinder_ae law.eq ls,
    cylinder_ae (representative_slot (cropped_on w) off) ls] with x hx b d u
  rw [← plain_extend lr sub]
  have q := hx (J:=closedBall (0:Space) R) (ε:=1) (V:=fun _ _ => 1) (ψ:=fun _ => 1)
    (f:=fun i => cropped L g i x) (g:=fun i => G i x) (φ:=fun _ _ => 1)
    (fun _ => Or.inr rfl) zero_lt_one le_rfl zero_le_one b u d
    (fun i => off i x) (by simp [probe])
  simpa only [probe,one_mul,plain,slots,Pi.sub_apply,Function.uncurry] using q
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
