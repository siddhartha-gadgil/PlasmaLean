/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidShift

/-! # Follow the labelled meridian continuously through an entire turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Compose the single-step ambient maps. -/
def chain (e : EmbeddedTorus R z) (s : ℝ) : ℕ → ℂ ≃ₜ ℂ
  | 0 => Homeomorph.refl _
  | n+1 => (chain e s n).trans (shift e (n*s) s)

/-- The number of terms is fixed while the size of each step varies. -/
theorem chain_cont (e : EmbeddedTorus R z) (n : ℕ) :
    Continuous (fun p : ℝ × ℂ => chain e p.1 n p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n h =>
    have k : Continuous (fun p : ℝ × ℂ => (((n:ℝ)*p.1,p.1),chain e p.1 n p.2)) :=
      ((continuous_const.mul continuous_fst).prodMk continuous_fst).prodMk h
    simp only [chain,Homeomorph.trans_apply,shift_apply]
    have y := (displacement_cont e).comp k
    simp only [Function.comp_def] at y
    exact h.add y

/-- Every member of the short-step composition agrees with the correct label. -/
theorem chain_eq (e : EmbeddedTorus R z) (s : ℝ) (n : ℕ)
    (h : ∀ m : ℕ, m < n → Short R z (m*s) s) (a : ℝ) :
    chain e s n (sectionAt R z (a,0)) = sectionAt R z (a,n*s) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,Homeomorph.trans_apply,ih (fun m hm => h m (Nat.lt_succ_of_lt hm)),
      (h n (Nat.lt_succ_self n)).shift_eq, Nat.cast_succ,add_mul,one_mul]

/-- A continuous one-turn family of planar homeomorphisms carrying the initial
meridian to the meridian at the specified azimuth, with no relabelling. -/
theorem follow (e : EmbeddedTorus R z) :
    ∃ F : ℝ → ℂ ≃ₜ ℂ, Continuous (fun p : ℝ × ℂ => F p.1 p.2) ∧
      ∀ t ∈ Icc 0 (2*π), ∀ a, F t (sectionAt R z (a,0)) = sectionAt R z (a,t) := by
  obtain ⟨d,pd,h⟩ := uniform_step e
  obtain ⟨n,hn⟩ := exists_nat_gt (2*π/d)
  have pn : 0 < (n:ℝ) := (by positivity : 0 < 2*π/d).trans hn
  refine ⟨fun t => chain e (t/n) n, (chain_cont e n).comp
    ((continuous_fst.div_const _).prodMk continuous_snd),fun t ht a => ?_⟩
  have l := div_nonneg ht.1 pn.le
  have k : |t/n| < d := by
    rw [abs_of_nonneg l,div_lt_iff₀ pn,mul_comm d]
    exact ht.2.trans_lt ((div_lt_iff₀ pd).mp hn)
  have eq : n * (t/n) = t := mul_div_cancel₀ _ pn.ne'
  refine (chain_eq e (t/n) n ?_ a).trans (by rw [eq])
  intro m hm
  have mi : (m:ℝ) ≤ n := by exact_mod_cast hm.le
  exact h _ ⟨mul_nonneg (Nat.cast_nonneg _) l,
    (mul_le_mul_of_nonneg_right mi l).trans (eq.le.trans ht.2)⟩ _ k

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
