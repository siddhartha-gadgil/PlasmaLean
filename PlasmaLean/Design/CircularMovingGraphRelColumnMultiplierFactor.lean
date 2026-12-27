/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierLocal

/-! # The two one-point multiplier families -/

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

variable {T η Z P L : ℝ} {v ψ : ℝ → ℝ} {G : (ℝ × ℝ) × Space → ℝ}

def plain (z : (ℝ × ℝ) × Space) := beta z.1.2

theorem plain_factor (T P : ℝ) : Factor T P 0 (fun _ => 1) plain := by
  have h : ContDiff ℝ ∞ plain := beta_smooth.comp (contDiff_snd.comp contDiff_fst)
  refine ⟨fun _ _ _ => h.contDiffAt,fun _ _ y => (beta_pos y.1).le,?_,?_⟩
  · intro t _ y
    simp only [plain,mul_one]
    linarith [beta_pos y.1]
  intro t _ y _ _ i
  simp [rot,AngleTest.curve,Function.comp_def,plain]

variable {α B : ℝ} {F : ℝ × ℝ → Space}

theorem corrected_factor (g : Corrector α B) (ε : ℝ) (q : P ≤ B)
    (f : ContDiff ℝ ∞ F) (e : ∀ t ∈ Icc 0 T, ∀ z, ‖F (t,z)‖ ≤ B) :
    Factor T P (2*g.C^2) (w ε) (g.weighted ε beta F) := by
  refine ⟨fun x _ h => g.weighted_smooth beta_smooth f h x ε,?_,?_,?_⟩
  · intro t ht y
    have v := mul_nonneg (beta_pos y.1).le (Compensated.wp ε ‖y.2‖)
    exact (mul_nonneg (by norm_num) v).trans (g.sandwich ε (e t ht y.1) y.2).1
  · intro t ht y
    have v := mul_nonneg (beta_pos y.1).le (Compensated.wp ε ‖y.2‖)
    apply (g.sandwich ε (e t ht y.1) y.2).2.trans
    change 5/4*(beta y.1 * w ε ‖y.2‖) ≤ _
    change 0 ≤ beta y.1 * w ε ‖y.2‖ at v
    linarith
  intro t ht y m n i
  apply (g.rot_weighted ε (e t ht y.1) m (n.trans q) i).trans
  have v := mul_nonneg (beta_pos y.1).le (Compensated.wp ε ‖y.2‖)
  change 0 ≤ beta y.1 * w ε ‖y.2‖ at v
  have s := (g.sandwich ε (e t ht y.1) y.2).1
  have u : beta y.1 * w ε ‖y.2‖ ≤ 2 * g.weighted ε beta F ((t,y.1),y.2) := by
    change 3/4 * (beta y.1 * w ε ‖y.2‖) ≤ _ at s
    linarith
  exact (mul_le_mul_of_nonneg_right u (show 0 ≤ g.C^2 * ‖y.2‖^2 by positivity)).trans_eq
    (by ring)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
