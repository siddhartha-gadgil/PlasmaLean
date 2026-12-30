/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltShiftCost

/-! # Integrate the shift bound with a rate-independent time budget -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

variable {B₀ z : ℝ}

theorem total_to {l : ℝ → ℝ} (c : Continuous l)
    (h : ∀ s ∈ Icc 0 S, 0 ≤ l s) (ht : t ∈ Icc 0 S) :
    (∫ x in (0:ℝ)..t, l x) ≤ ∫ x in (0:ℝ)..S, l x := by
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _
    (c.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact h _ (Ioc_subset_Icc_self hs)

theorem Control.impulse_bound (h : Control m b rate A L S U V₀ δ g d η θ)
    (x : Radius m b c A X) (y : Radius m b c L Y) (la : A ≤ L)
    (cap : Budget r C H A L S J) (pb : 0 ≤ B₀) (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (ht : t ∈ Icc 0 T) (sm : ∀ s ∈ Icc 0 t, scan A f K s ≤ z) :
    |impulse m g K f t 0| ≤
      lowCost S C ρ q * (1 + ∫ s in (0:ℝ)..t, size k p u H s) * (X * U * U) +
      (tailCost S J B₀ q + 1) * z * (Y * V₀) := by
  have l := shift_law r (b:=g) h.smooth ck ht
  let B := lowCost S C ρ q * (1 + ∫ s in (0:ℝ)..t, size k p u H s) * (X * U)
  let D := (tailCost S J B₀ q + 1) * z * Y
  have i := h.contH.const_mul B
  have j := h.contG.const_mul D
  have shift (ξ) (s : ξ ∈ Icc 0 t) := h.at_shift x y la cap pb src ck hk nk ht sm s
  have ts := Icc_subset_Icc_right cap.caps.time ht
  have g := from_zero ht.1 (i.add j) shift
  simp only [Pi.add_apply] at g
  rw [l.2,abs_neg,intervalIntegral.integral_add (i.intervalIntegrable _ _)
    (j.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at g
  have p₀ := (integral_nonneg h.nonnegJ).trans h.boundJ
  have p₁ := zero_le_one.trans x.one
  have p₂ := zero_le_one.trans y.one
  have p₃ := size_integral k p u H ht.1
  have p₄ := lowCost_nonneg S C ρ q
  have p₅ := tail_nonneg pb S J q
  have p₆ := (scan_nonneg A f K ht.1).trans (sm t ⟨ht.1,le_rfl⟩)
  refine g.trans ?_
  rw [← mul_assoc _ (X * U) U,← mul_assoc _ Y V₀]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((total_to h.contH h.nonnegH ts).trans h.boundH) (mul_nonneg (mul_nonneg p₄ (add_nonneg zero_le_one p₃)) (mul_nonneg p₁ p₀)))
    (mul_le_mul_of_nonneg_left ((total_to h.contG h.nonnegG ts).trans h.boundG)
      (mul_nonneg (mul_nonneg p₅ p₆) p₂))


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
