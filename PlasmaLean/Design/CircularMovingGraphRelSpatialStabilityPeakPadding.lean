/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakWrap

/-! # A uniform majorant outside the tube of observation -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}
variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


def padding (L C J : ℝ) := 4 * |J| + 2 * countCeiling L C

theorem padding_pos (L C J : ℝ) : 0 ≤ padding L C J := by
  have := count_nonneg L C
  unfold padding
  positivity

theorem field_bound (a : Tail.Budget r C d A L S J) (hs : s ∈ Icc 0 T) (x : Space) :
    ‖(E k p u).val s x‖ ≤ J ∧ ‖(B k p D u).val s x‖ ≤ J := by
  have l := a.fixed s hs
  refine ⟨((observedE k p u s).norm_coe_le_norm x).trans ((size_E _ _ _ _ _).trans l),?_⟩
  have g : ‖(B k p D u).val s x‖ ≤ ‖observedB k p u s‖ + d :=
    (norm_add_le (observedB k p u s x) (D.val s x)).trans
      (add_le_add ((observedB k p u s).norm_coe_le_norm _) (a.caps.winding _ _))
  unfold size at l
  linarith [le_abs_self d,norm_nonneg (observedE k p u s)]

theorem padded (a : Tail.Budget r C d A L S J) (hs : s ∈ Icc 0 T) (y : Space) :
    Compared A (E k p u) (B k p D u) y s (f s) (fun _ => padding L C J) := by
  have c := count_nonneg L C
  have l : 2*countCeiling L C ≤ padding L C J :=
    le_add_of_nonneg_left (by positivity)
  have tr := (measurePreserving_add_right (volume : Measure Space) y).quasiMeasurePreserving
  have i := (L1.integrable_coeFn (f s)).prod_right_ae
  have a₀ := (r.evolution.box _ hs).mono (a.caps.phase _ hs)
  have n : ∀ᵐ x : Space, (∫ z, |f s (x,z)| ∂Species.μ) ≤ countCeiling L C := by
    filter_upwards [Measure.ae_ae_of_ae_prod a₀,Measure.ae_ae_of_ae_prod (a.caps.support s hs)]
      with x b o
    exact count_bound b o
  have z : ∀ᵐ x : Space, mass A (f s) x ≤ padding L C J := by
    filter_upwards [i,n] with x j h
    exact (setIntegral_le_integral j.abs (ae_of_all _ fun _ => abs_nonneg _)).trans
      (h.trans ((by linarith only [c] : countCeiling L C ≤ 2*countCeiling L C).trans l))
  refine ⟨?_,?_,z,tr.ae z⟩
  · filter_upwards [n,tr.ae n,i,tr.ae i] with x b e o j
    refine le_trans ?_ l
    rw [two_mul]
    refine le_trans ?_ (add_le_add e b)
    rw [← integral_add j.abs o.abs]
    apply integral_mono_ae (j.sub o).abs (j.abs.add o.abs)
    exact ae_of_all _ fun _ => abs_sub _ _
  filter_upwards with x
  obtain ⟨e₁,b₁⟩ := field_bound a hs x
  obtain ⟨e₂,b₂⟩ := field_bound a hs (x+y)
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add e₂ e₁))
    ((norm_sub_le _ _).trans (add_le_add b₂ b₁))).trans ?_
  unfold padding
  linarith only [le_abs_self J,c]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
