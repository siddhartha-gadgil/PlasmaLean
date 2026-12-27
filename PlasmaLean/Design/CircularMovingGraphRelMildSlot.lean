/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildMask

/-! # Truncation for species with no production -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {S : Set (Fin 6)} {M N : ℝ} {x : Total}

def clipOnly (S : Set (Fin 6)) (M : ℝ) (x : Total) :=
  mask S (clip M x) + mask Sᶜ x

theorem clipOnly_ae (S : Set (Fin 6)) (M : ℝ) (x : Total) :
    ∀ᵐ z ∂ν, (z.2.1 ∈ S → clipOnly S M x z = bound M (x z)) ∧
      (z.2.1 ∉ S → clipOnly S M x z = x z) := by
  filter_upwards [Lp.coeFn_add (mask S (clip M x)) (mask Sᶜ x),
    mask_ae S (clip M x),mask_ae Sᶜ x,clip_ae M x] with z a b c d
  rw [clipOnly,a,Pi.add_apply,b,c]
  by_cases h : z.2.1 ∈ S <;> simp [marked,h,d]

theorem clipOnly_cap (S : Set (Fin 6)) (a : 0 ≤ M) (x : Total) :
    Capped S M (clipOnly S M x) := by
  filter_upwards [clipOnly_ae S M x] with z e h
  rw [e.1 h,bound]
  exact ⟨le_max_right _ _,max_le (min_le_right _ _) a⟩

theorem Box.clipOnly (b : Box N x) (S : Set (Fin 6)) (M : ℝ) :
    Box N (Mild.clipOnly S M x) := by
  filter_upwards [clipOnly_ae S M x,b] with z e h
  by_cases l : z.2.1 ∈ S
  · rw [e.1 l,bound]
    exact ⟨le_max_right _ _,max_le ((min_le_left _ _).trans h.2) (h.1.trans h.2)⟩
  rwa [e.2 l]

theorem Capped.fix (c : Capped S M x) : clipOnly S M x = x := by
  apply Lp.ext
  filter_upwards [clipOnly_ae S M x,c] with z e h
  by_cases l : z.2.1 ∈ S
  · rw [e.1 l,bound,min_eq_left (h l).2,max_eq_left (h l).1]
  exact e.2 l

theorem clipOnly_lip (S : Set (Fin 6)) (M : ℝ) : LipschitzWith 1 (clipOnly S M) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [clipOnly_ae S M u,clipOnly_ae S M v,
    Lp.coeFn_sub (clipOnly S M u) (clipOnly S M v),Lp.coeFn_sub u v] with z a b e f
  rw [e,f,Pi.sub_apply,Pi.sub_apply]
  by_cases l : z.2.1 ∈ S
  · rw [a.1 l,b.1 l]
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using
      (bound_lip M).dist_le_mul (u z) (v z)
  rw [a.2 l,b.2 l]

variable {F : ℝ → Total → Total} {K : ℝ≥0} {T : ℝ}

theorem Gain.clipOnly (g : Gain F K T) (S : Set (Fin 6)) (M : ℝ) :
    Gain (fun t x => F t (Mild.clipOnly S M x)) K T := by
  have c := clipOnly_lip S M
  refine ⟨g.joint.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd)),?_⟩
  intro t ht
  simpa only [mul_one,Function.comp_def] using (g.lip t ht).comp c

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
