/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSlope
public import PlasmaLean.Design.CircularMovingGraphRelColumnCompact

/-! # A common bound on the five characteristic derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Pulse.Sample (Singular)

variable {m : Fin 6 → ℝ} {L σ : ℝ} {rate : Fin 6 → ℝ → ℝ} {j : Fin 3}

theorem mode_majorant (f : ℝ → Fin 3 → ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ σ j, Mode σ j → f σ j ≤ B := by
  let g := fun i => |f 1 i| + |f (-1) i| + |f 0 i|
  have a (i) : 0 ≤ g i := by unfold g; positivity
  refine ⟨∑ i, g i,Finset.sum_nonneg fun i _ => a i,?_⟩
  intro σ j h
  apply (le_abs_self _).trans
  apply le_trans _ (Finset.single_le_sum (f:=g) (fun i _ => a i) (Finset.mem_univ j))
  unfold g
  rcases h with h | h
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl | rfl <;>
      linarith [abs_nonneg (f 1 j),abs_nonneg (f (-1) j),abs_nonneg (f 0 j)]
  rw [h.1]
  linarith [abs_nonneg (f 1 j),abs_nonneg (f (-1) j)]

def slopeBound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (sg : Singular L rate)
    (S ρ M N F σ : ℝ) (j : Fin 3) : ℝ := by
  classical
  exact if l : Mode σ j then (current_cost pm l q sg S ρ M N F).choose else 0

theorem slope_estimate (pm : ∀ i, 0 < m i) (l : Mode σ j)
    {q : Fin 6 → ℝ} (sg : Singular L rate)
    {T ρ M N P S F δ t : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {hr : ∀ i, Measurable (rate i)}
    {D H : Field} {x₀ : Total} {f : ℝ → Total} {χ : Space → ℝ}
    (r : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain hr δ) x₀ T f)
    (sf : Supported T f) (sn : Supported T (fun v => a.net hr δ v (f v)))
    (le : S ≤ T) (pl : P ≤ L) (pd : 0 < δ) (box : ∀ s ∈ Icc 0 T, Box (M+s*N) (f s))
    (cap : ∀ s ∈ Icc 0 S, ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f s z = 0)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (i : ∫ x, |χ x| = 1)
    (ht : t ∈ Icc 0 S)
    (b : ∀ s ∈ Icc 0 t, ∀ x, χ (x - (σ*(s-t)) • axis) ≠ 0 →
        ‖D.val s x‖ + ‖H.val s x‖ ≤ F)
    (e : ∀ s ∈ Icc 0 t, Pulse.moment (sideW m q σ j t χ) s (f s) = 0) :
    |∫ s in (0:ℝ)..t, Pulse.moment (gradientW m q σ j t χ) s (f s)| ≤
      slopeBound pm q sg T ρ M N F σ j := by
  classical
  have cut {g : ℝ → Total} (h : Supported T g) : Supported S g := by
    obtain ⟨C,cp,o⟩ := h
    exact ⟨C,cp,fun s hs => o s (Icc_subset_Icc_right le hs)⟩
  have a' : Solves (transport m q pm D H 1) (ρ+δ⁻¹) ((a.prefix le).gain hr δ) x₀ S f :=
    ⟨r.cont,fun s hs => r.equation s (Icc_subset_Icc_right le hs)⟩
  obtain ⟨_,est⟩ := (current_cost pm l q sg T ρ M N F).choose_spec
  have w := est (a:=a.prefix le) (h:=hr) a' (cut sf) (cut sn) le pl pd
    (fun s hs => box s (Icc_subset_Icc_right le hs)) cap c k ht b e
  rw [i,mul_one] at w
  rw [slopeBound,dite_eq_left l]
  exact w

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
