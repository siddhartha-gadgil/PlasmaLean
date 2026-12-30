/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSupplies
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapShiftLaw

/-! # Bound the integral over shortened light rays -/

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

theorem tail_nonneg (p : 0 ≤ B₀) (S J : ℝ) (q : Fin 6 → ℝ) : 0 ≤ tailCost S J B₀ q + 1 := by
  have := workCost_pos S q
  unfold tailCost
  positivity

theorem Control.at_shift (h : Control m b rate A L S U V₀ δ g d η θ)
    (x : Radius m b c A X) (y : Radius m b c L Y) (la : A ≤ L)
    (cap : Budget r C H A L S J) (pb : 0 ≤ B₀) (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (ht : t ∈ Icc 0 T) (sm : ∀ s ∈ Icc 0 t, scan A f K s ≤ z) (hξ : ξ ∈ Icc 0 t) :
    |slope m g K f t ξ| ≤
      (lowCost S C ρ q * (1 + ∫ s in (0:ℝ)..t, size k p u H s) * (X * U)) * η ξ +
      ((tailCost S J B₀ q + 1) * z * Y) * θ ξ := by
  have s := Icc_subset_Icc_right (ht.2.trans cap.caps.time) hξ
  have t₀ : t-ξ ∈ Icc 0 t := ⟨sub_nonneg.mpr hξ.2,sub_le_self _ hξ.1⟩
  have j := h.running_majorant x y s
  have est := (h.later pm x y ck.continuous t s).cone j cap src ck hk nk la
    (Icc_subset_Icc_right ht.2 t₀)
  have v := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl t₀.1 t₀.2
    (ae_of_all _ (fun s => zero_le_one.trans (size_one k p u H s)))
    ((size_cont k p u H).intervalIntegrable _ _)
  refine est.trans ?_
  rw [mul_assoc _ (X * U),mul_assoc _ Y]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl v) (lowCost_nonneg ..)) j.left)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sm _ t₀)
      (tail_nonneg pb _ _ _)) j.nonneg)


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
