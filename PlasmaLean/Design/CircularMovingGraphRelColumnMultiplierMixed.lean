/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierActual

/-! # The unweighted multiplier and the mixed family -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {η : ℝ}

theorem plain_ready (i : Fin 6) (P₀ : ℝ) (p : 0 < η) :
    Ready r i η P₀ 0 1 (fun _ => 1) plain := by
  refine ⟨plain_factor T P₀,fun _ _ y => ?_,Eventually.of_forall fun x q _ _ => ?_⟩
  · simp only [plain,mul_one]
    linarith [beta_pos y.1]
  have b := (beta_smooth.differentiable (by simp) x.2).hasDerivAt
  have a := b.comp_hasFDerivAt (x,q)
    ((hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).comp (x,q) (hasFDerivAt_fst (𝕜:=ℝ)))
  have j : AngleTest.lap (fun p => plain (x,p)) q = 0 := by
    simp [lap_eq,rot,AngleTest.curve,Function.comp_def,plain]
  rw [applied,j,mul_zero,add_zero,mul_one,one_mul]
  have eq : fderiv ℝ plain (x,q) = _ := a.fderiv
  rw [eq]
  change |deriv beta x.2 * Kinetic.velocity (i,q) 2| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (beta_slope _) (normal_speed _ _) (abs_nonneg _) (beta_pos _).le).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (strip_nonneg _ _) p.le)) (beta_pos _).le)

def Accept (α ε : ℝ) (v : ℝ → ℝ) : Prop :=
  v = (fun _ => 1) ∨ (0 < α ∧ v = w ε)

theorem Accept.kind {α ε : ℝ} {v : ℝ → ℝ} (h : Accept α ε v) :
    v = w ε ∨ v = (fun _ => 1) :=
  h.elim Or.inr (fun p => Or.inl p.2)

theorem Ready.enlarge {i : Fin 6} {G : (ℝ × ℝ) × Space → ℝ} {v : ℝ → ℝ}
    {P₀ A A' C C' : ℝ} (h : Ready r i η P₀ A C v G) (p : 0 < η)
    (l : A ≤ A') (u : C ≤ C') : Ready r i η P₀ A' C' v G := by
  refine ⟨⟨h.smooth,h.nonneg,h.major,?_⟩,h.minor,?_⟩
  · intro t ht y f g j
    apply (h.angle t ht y f g j).trans
    gcongr
    exact h.nonneg _ ht _
  filter_upwards [h.estimate,Line.slab_interior T] with x hx ht q b d
  have k := Ioo_subset_Icc_self ht
  have n : 0 ≤ beta x.2 * v ‖q‖ := by
    linarith only [h.nonneg x.1 k (x.2,q),h.major x.1 k (x.2,q)]
  have m := strip_nonneg η x
  apply (hx q b d).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity)) n

theorem mixed (i : Fin 6) {α : ℝ} (law : ∀ s, 0 < s → angle i s = α/s^3)
    (P₀ : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 1 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∀ {ε : ℝ} {v : ℝ → ℝ}, η ≤ ε → Accept α ε v →
      ∃ G, Ready r i η P₀ A C v G := by
  by_cases p : 0 < α
  · obtain ⟨A,C,a,_,h⟩ := corrected r i p law P₀
    refine ⟨A,max C 1,a,le_max_right _ _,fun η j u ε v l e => ?_⟩
    rcases e with rfl|⟨_,rfl⟩
    · exact ⟨_,Ready.enlarge r (plain_ready r i P₀ j) j a (le_max_right _ _)⟩
    obtain ⟨G,g⟩ := h η j u ε l
    exact ⟨G,Ready.enlarge r g j le_rfl (le_max_left _ _)⟩
  refine ⟨0,1,le_rfl,le_rfl,fun η j _ ε v _ e => ?_⟩
  rcases e with rfl|⟨a,_⟩
  · exact ⟨_,plain_ready r i P₀ j⟩
  exact (p a).elim

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
