/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyBand

/-! # Removing the profile and transport errors away from zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

open Translate
variable {ρ Y : ℝ} {α : Fin 6 → ℝ} {b : ScalePath} {X : ℕ → Weight}

theorem bounded_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (h : SmallL1 μ G) (n : ∀ x, 0 ≤ v x) (q : ∀ᵐ x ∂μ, v x ≤ Y) :
    Tendsto (fun k => ∫ z, v z * |G k z| ∂μ) atTop (𝓝 0) := by
  have t := h.limit.const_mul Y
  rw [mul_zero] at t
  refine squeeze_zero (fun k => integral_nonneg fun z => mul_nonneg (n z) (abs_nonneg _)) ?_ t
  intro k
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (n z) (abs_nonneg _))
    ((h.finite k).abs.const_mul Y)
  exact q.mono fun x l => mul_le_mul_of_nonneg_right l (abs_nonneg _)

theorem profile_zero (w : RingTest A D ρ R φ)
    (u : Dynamics A D R masses angle δ V U)
    (bound : ∀ᵐ x ∂volume.restrict (sectionSet A D), ‖U x‖ ≤ Y)
    (h : c.CompactLaw r Q (D ×ˢ band ρ R) α b X) (a : A ≤ T) :
    Tendsto (fun n => profileCost (zone A D R) (c.phase r) (X n)
      (adjointLimit masses (charges e) angle U φ)) atTop (𝓝 0) := by
  simp_rw [w.profile]
  rw [← Finset.sum_const_zero (s:=(Finset.univ : Finset (Fin 6))) (M:=ℝ)]
  apply tendsto_finsetSum
  intro i _
  obtain ⟨B,t⟩ := u.dual_bound w.probe i (charges e) bound
  have eq : (zone A D R).restrict (Prod.snd ⁻¹' band ρ R) = shell A D ρ R :=
    section_restrict (band_compact ρ R).measurableSet (band_subset ρ R)
  have g : SmallL1 (shell A D ρ R)
      (fun n y => test (X n) i y - c.phase r i y.1 y.2) :=
    (section_small_iff w.probe.closed.measurableSet).mpr (h.density i A a)
  simp only [distanceTo,abs_sub_comm (c.phase r i _ _)]
  apply bounded_error g (fun y => abs_nonneg (adjointLimit masses (charges e) angle U φ i y)) (Y:=B)
  rw [← eq]
  exact ae_restrict_of_ae t

def sheetError (α : Fin 6 → ℝ) (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (X : Weight)
    (i : Fin 6) (y : XP) :=
  c.kinetic r i (α i) (X i) (unpack y) - c.emission Q i (unpack y)

theorem residual_point (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (χ : Weight) (Q : Fin 6 → ℝ × ℝ → Space → ℝ)
    (U : Spacetime → Values) (i : Fin 6) (y : XP) (hy : 0 < ‖y.2‖) :
    |c.source Q i y.1 y.2 - generator masses (charges e) angle U χ i y| ≤
      |sheetError c r α Q χ i y| + |charges e i| * fieldGap c r U y.1 *
        ‖Wedge.Remove.grad (χ i) (unpack y)‖ := by
  apply le_trans _ (add_le_add (le_refl _) (stream_gap c r U χ i y))
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (abs_add_le (sheetError c r α Q χ i y)
    (drift masses (charges e) χ i U y - fderiv ℝ (χ i) (unpack y) (1,c.driver r i (unpack y))))
  unfold generator test lapWeight sheetError Coordinates.kinetic
  rw [law i _ hy]
  change |_ - _ - c.emission Q i (unpack y)| = |(_ - _ - _) + (_ - _)|
  congr 1
  ring_nf
  rfl

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
