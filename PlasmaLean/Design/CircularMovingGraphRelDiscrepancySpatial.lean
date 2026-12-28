/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyProfile

/-! # Control by the spatially mollified gradient at the remaining scale -/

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

open Column.Change.Wedge.Remove (sliceP grad)

def spatialPrice (φ : Weight) (U : Spacetime → Values) (b : ScalePath)
    (n : ℕ) (i : Fin 6) (y : XP) :=
  test φ i y * (|charges e i| * fieldGap c r U y.1) *
    ‖fderiv ℝ (sliceP (c.spatial r b n i) (unpack y)) y.2‖

def spatialCost (μ : Measure XP) (φ : Weight) (U : Spacetime → Values) (b : ScalePath)
    (n : ℕ) :=
  ∑ i, ∫ y, spatialPrice c r φ U b n i y ∂μ

theorem spatial_extend (w : RingTest A D ρ R φ)
    (U : Spacetime → Values) (b : ScalePath) (n : ℕ) (i : Fin 6) :
    let g := spatialPrice c r φ U b n i
    (Integrable g (shell A D ρ R) ↔ Integrable g (zone A D R)) ∧
      (∫ y, g y ∂shell A D ρ R) = ∫ y, g y ∂zone A D R := by
  intro g
  refine section_extend (band_compact ρ R).measurableSet (band_subset ρ R) ?_
  filter_upwards with y e
  have t : test φ i y = 0 :=
    show φ i (unpack y) = 0 from image_eq_zero_of_notMem_tsupport (w.outside i y e)
  simp [g, spatialPrice, t]

theorem residual_species (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (w : RingTest A D ρ R φ)
    (h : c.CompactLaw r Q (D ×ˢ band ρ R) α b X) (a : A ≤ T)
    (u : Measurable U) (g : ∀ᵐ x ∂volume.restrict (sectionSet A D), fieldGap c r U x ≤ Y)
    (i : Fin 6) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n,
      Integrable (spatialPrice c r φ U b n i) (zone A D R) ∧
      (∫ y, test φ i y *
        |c.source Q i y.1 y.2 - generator masses (charges e) angle U (X n) i y|
        ∂shell A D ρ R) ≤ (∫ y, spatialPrice c r φ U b n i y ∂zone A D R) + err n := by
  have j := w.probe.closed
  obtain ⟨M,m⟩ := w.probe.test_bound i
  have p (y : XP) : 0 ≤ test φ i y := w.probe.nonneg i (unpack y)
  have q (y : XP) : test φ i y ≤ M := (le_abs_self _).trans (m y)
  have v := w.probe.test_meas i
  have e : SmallL1 (shell A D ρ R) (fun n => sheetError c r α Q (X n) i) :=
    (section_small_iff j.measurableSet).mpr (h.residual i A a)
  obtain ⟨t,d⟩ := gradient_replace c r h j (band_compact ρ R) a i u g v p q
  have l := d.add (bounded_error e p (ae_of_all _ q))
  rw [add_zero] at l
  refine ⟨_,l,fun n => ?_⟩
  have x := spatial_extend c r w U b n i
  refine ⟨x.1.mp (t n).2,?_⟩
  have y := (e.finite n).abs.bdd_mul v.aestronglyMeasurable (ae_of_all _ m)
  dsimp only
  rw [← x.2,← add_assoc]
  erw [add_sub_cancel,← integral_add (t n).1 y]
  apply integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg (p y) (abs_nonneg _))
    ((t n).1.add y)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (band_compact ρ R).measurableSet)] with z hz
  have a₀ := mul_le_mul_of_nonneg_left (residual_point c r law (X n) Q U i z
    (w.positive.trans_le hz.1)) (p z)
  rw [mul_add,← mul_assoc,add_comm] at a₀
  exact a₀

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
