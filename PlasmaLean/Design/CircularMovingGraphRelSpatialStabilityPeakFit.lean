/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPadding

/-! # A translated profile supplies the full retarded-field majorant -/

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


theorem local_shift (a : Fits D H f x A β τ V Z) (m : ‖y‖ ≤ 1) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ∀ᵐ z : Space, z ∈ ball x (2*τ+3) →
      let cost := shiftCost V Z y (s,z-x)
      phaseShift (f s) y z ≤ cost ∧ fieldShift D H y s z ≤ cost ∧
      mass A (f s) z ≤ cost ∧ mass A (f s) (z+y) ≤ cost := by
  filter_upwards [a.approx] with s hs
  have i := (L1.integrable_coeFn (f s)).prod_right_ae
  have g : ∀ᵐ z : Space, z ∈ ball x (2*τ+5) →
      Snapshot D H s (f s) z A β (V (s,z-x)) (Z (s,z-x)) := by
    filter_upwards [(measurePreserving_add_right volume (-x)).quasiMeasurePreserving.ae hs]
      with z hz n
    have h := hz (by rwa [← sub_eq_add_neg,mem_ball_zero_iff,← dist_eq_norm])
    rwa [← sub_eq_add_neg,sub_add_cancel] at h
  have h := (measurePreserving_add_right (volume : Measure Space) y).quasiMeasurePreserving
  filter_upwards [g,h.ae g,i,h.ae i] with z l b c d p
  have u := l (ball_subset_ball (by linarith) p)
  have j : z+y ∈ ball x (2*τ+5) := by
    rw [mem_ball] at p ⊢
    apply (dist_triangle _ z _).trans_lt
    rw [dist_eq_norm (z+y) z,add_sub_cancel_left]
    linarith
  have w := b j
  simp only [shiftCost,Prod.mk_add_mk,add_zero]
  rw [show z-x+y = z+y-x by abel]
  refine ⟨?_,u.field_shift w,?_,?_⟩
  · exact (u.phase_shift w c d).trans (le_mul_of_one_le_left
      (add_nonneg (add_nonneg (a.pos _) (a.pos _)) (norm_nonneg _)) (by norm_num))
  · refine (u.tail c).trans ?_
    linarith only [a.pos (s,z-x),a.pos (s,z+y-x),norm_nonneg (V (s,z+y-x)-V (s,z-x))]
  refine (w.tail d).trans ?_
  linarith only [a.pos (s,z-x),a.pos (s,z+y-x),norm_nonneg (V (s,z+y-x)-V (s,z-x))]

theorem Fits.cover (j : Fits (E k p u) (B k p D u) f x A β τ V Z)
    (a : Tail.Budget r C d A L S J) (le : τ ≤ T) (m : ‖y‖ ≤ 1) :
    Cover r A (padding L C J) y (wrap (shiftCost V Z y) x τ (padding L C J)) τ := by
  refine ⟨wrap_control (shift_meas j.measurable j.meas y) (shift_pos j.pos _ _)
    (padding_pos ..) x τ,?_⟩
  filter_upwards [local_shift j m,ae_restrict_mem measurableSet_Ioc] with s h hs
  have b := padded a (show s ∈ Icc 0 T from ⟨hs.1.le,hs.2.trans le⟩) y
  constructor
  · filter_upwards [b.phase,h] with z l v
    unfold wrap
    split
    · exact le_min l (v ‹_›).1
    exact l
  · filter_upwards [b.field,h] with z l v
    unfold wrap
    split
    · exact le_min l (v ‹_›).2.1
    exact l
  · filter_upwards [b.high,h] with z l v
    unfold wrap
    split
    · exact le_min l (v ‹_›).2.2.1
    exact l
  filter_upwards [b.moved,h] with z l v
  unfold wrap
  split
  · exact le_min l (v ‹_›).2.2.2
  exact l

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
