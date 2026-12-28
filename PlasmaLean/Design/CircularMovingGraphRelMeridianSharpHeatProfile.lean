/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatDerivatives

/-! # The transported profile and the residual terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath

variable {W D V : Space → ℝ}

def variance (D : Space → ℝ) (s b : ℝ) (p : Space) := b^2 + cubic s * D p

def shift (V : Space → ℝ) (s y : ℝ) (p : Space) := y + s * V p

def profile (W D V : Space → ℝ) (s b y : ℝ) (p : Space) :=
  W p * bell (variance D s b p) (shift V s y p)

theorem variance_pos (d : ∀ p, 0 < D p) (pb : 0 < b) (s : ℝ) (p : Space) :
    0 < variance D s b p :=
  add_pos_of_pos_of_nonneg (pow_pos pb _) (mul_nonneg (cubic_nonneg _) (d p).le)

theorem profile_smooth (w : ContDiff ℝ ∞ W) (d : ContDiff ℝ ∞ D)
    (v : ContDiff ℝ ∞ V) (pos : ∀ p, 0 < D p) (pb : 0 < b) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ × Space => profile W D V z.1 b z.2.1 z.2.2) := by
  have q (z : ℝ × ℝ × Space) : 0 < variance D z.1 b z.2.2 := variance_pos pos pb _ _
  have i : ContDiff ℝ 2 (fun z : ℝ × ℝ × Space => variance D z.1 b z.2.2) :=
    contDiff_const.add ((cubic_smooth.comp contDiff_fst).mul
      ((d.of_le (by simp)).comp (contDiff_snd.snd)))
  have j : ContDiff ℝ 2 (fun z : ℝ × ℝ × Space => shift V z.1 z.2.1 z.2.2) :=
    contDiff_snd.fst.add (contDiff_fst.mul ((v.of_le (by simp)).comp contDiff_snd.snd))
  exact ((w.of_le (by simp)).comp contDiff_snd.snd).mul
    (((j.pow 2).neg.div (contDiff_const.mul i)
      (fun z => mul_ne_zero (by norm_num) (q z).ne')).exp.div (i.sqrt (fun z => (q z).ne'))
        (fun z => (sqrt_pos_of_pos (q z)).ne'))

/-- A linear combination of the integrable remainders. The prefactors
encode the powers of time gained in the transported coordinates. -/
def residual (c : Fin 5 → ℝ) (s u x : ℝ) :=
  c 0 * bell u x + c 1 * (s * first u x) + c 2 * (s^3 * second u x) +
    c 3 * (s^4 * third u x) + c 4 * (s^6 * fourth u x)

theorem residual_bound {c : Fin 5 → ℝ} (h : ∀ j, |c j| ≤ K) (ps : 0 ≤ s) (u x : ℝ) :
    |residual c s u x| ≤ K * remainder s u x := by
  unfold residual remainder
  simp only [mul_add]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl) |>.trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg ps]
  gcongr <;> exact h _

def rotations (W D V : Space → ℝ) (i : Fin 3) (p : Space) : Fin 5 → ℝ :=
  ![rot i (rot i W) p,
    2*rot i W p*rot i V p + W p*rot i (rot i V) p,
    2*rot i W p*rot i D p + W p*rot i (rot i D) p,
    2*W p*rot i V p*rot i D p, W p*(rot i D p)^2]

theorem rotations_continuous (w : ContDiff ℝ ∞ W) (d : ContDiff ℝ ∞ D)
    (v : ContDiff ℝ ∞ V) (i : Fin 3) (j : Fin 5) :
    Continuous (fun p => rotations W D V i p j) := by
  have a {f : Space → ℝ} (u : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rot i f) :=
    rot_smooth (n:=∞) (by simpa using u) _
  have c := w.continuous
  have k := (a w).continuous
  have h := (a d).continuous
  have l := (a v).continuous
  have k₁ := (a (a w)).continuous
  have h₁ := (a (a d)).continuous
  have l₁ := (a (a v)).continuous
  fin_cases j <;> simp [rotations] <;> fun_prop

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
