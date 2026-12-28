/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabLocal

/-! # Streaming tests through any local field extension -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}

theorem move_zero {φ : Weight} {ρ : ℝ} {z : Space}
    (w : Windowed φ z ρ) {x : Space} (m : x ∉ ball z ρ)
    (e u : ℝ) (B : Values) (v : Cell) :
    integralTest (Transport.streaming masses (charges e) φ u x B) v = 0 := by
  simp [integralTest,Transport.streaming,w _ _ _ _ m]

theorem move_zero_off (l : Localized t D χ j ψ) (c : IsCompact D)
    {x : Space} (m : x ∉ D) {u : ℝ} (p : u ∈ Ioo 0 t)
    (e : ℝ) (B : Values) (v : Cell) :
    integralTest (Transport.streaming masses (charges e) (Column.tensor ψ j) u x B) v = 0 := by
  have q (i : Fin 6) (p' : Space) : fderiv ℝ (Column.tensor ψ j i) (u,x,p') = 0 :=
    fderiv_of_notMem_tsupport ℝ (l.zero c (y:=WithLp.toLp 2 (u,x)) p m i p')
  simp [integralTest,Transport.streaming,q]

theorem move_amount (w : Sample τ f S L C a s P F z g)
    (l : Localized t D χ j ψ) (c : IsCompact D) (lt : t ∈ Ioo 0 S)
    (pr : L ≤ R) (i : Integrable U (region t D))
    (b₀ : D ⊆ ball b r) (u : FieldOn T L e g Y H b r U) (a : t ≤ T)
    {z₀ : Space} {ρ : ℝ}
    (v : FieldData masses (charges e) t L g Y z₀ ρ V J)
    (win : Windowed (Column.tensor ψ j) z₀ ρ) :
    amount t R D (movePart e L g U (Column.tensor ψ j)) =
      streamLimit masses (charges e) t L g (Column.tensor ψ j) z₀ ρ V J H := by
  rw [iterated c (fun k => move_int l c w.bound e L R k i) (move_off l c g e U pr),
    streamLimit,intervalIntegral.integral_of_le lt.1.le]
  apply integral_congr_ae
  have m := slab_iterated ((w.shorten lt.2.le).regional.cells.mono fun _ h => h.limit)
  have pn : ∀ᵐ u : ℝ, u ≠ t := by simp [ae_iff]
  filter_upwards [u.compatible v a,m,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae pn] with s hx st hs n
  unfold Transport.tested
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y h => move_zero win h e s _ _)]
  apply integral_congr_ae
  filter_upwards [hx,st] with x h k
  rw [move_slice w.bound e U l.diff (s,x) k]
  by_cases j : x ∈ ball z₀ ρ
  · by_cases d : x ∈ D
    · rw [h (b₀ d) j]
      rfl
    have p : s ∈ Ioo 0 t := ⟨hs.1,lt_of_le_of_ne hs.2 n⟩
    rw [move_zero_off l c d p,move_zero_off l c d p]
  rw [move_zero win j,move_zero win j]

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
