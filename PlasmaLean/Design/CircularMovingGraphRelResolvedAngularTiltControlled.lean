/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMajorantSplit
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailNormal
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailTangent

/-! # A light-cone test with a controlled angular remainder -/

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
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

/-- The extra weight can be the initial impulse or the derivative
of a shortened ray. Only the difference from the angular term is billed. -/
structure Controlled (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ L S t : ℝ)
    (K : Space → ℝ) (b : Symbol) (c : Profile) (φ : Ray → Weight) (d : Space → ℝ) : Prop where
  symbol : Smooth b
  profile : ∀ i, Continuous (c i)
  family : Family φ
  bound : ∀ i (w : Ray) (v : Space), v ≠ 0 → ‖v‖ ≤ L →
    |normal m b i w v| ≤ d v ∧ ‖fderiv ℝ (normal m b i w) v‖ ≤ d v ∧
    |kappa (tangent m b i v) w| ≤ d v
  residual : ∀ i (w : Ray) (v : Space), v ≠ 0 → ‖v‖ ≤ L → ∀ s : ℝ, |t-s| ≤ S → ∀ y : Space,
    |K (y-(t-s) • (w:Space)) * (c i v + normal m b i w v) + φ w i (s,y,v) -
      (t-s) * K (y-(t-s) • (w:Space)) * AngleTest.operator (normal m b i w) v (rate i ‖v‖) δ| ≤
    |K (y-(t-s) • (w:Space))| * ((3+|S|)*d v)

def workCost (S : ℝ) (q : Fin 6 → ℝ) : ℝ := 3 + |S| + |S| * ‖q‖

theorem workCost_pos (S : ℝ) (q : Fin 6 → ℝ) : 0 ≤ workCost S q := by
  unfold workCost
  positivity


def rotation (m : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (δ : ℝ)
    (b : Symbol) (K : Space → ℝ) (t s : ℝ) (w : Ray) (z : Phase) : ℝ :=
  (t-s) * K (z.1-(t-s) • (w:Space)) *
    AngleTest.operator (normal m b z.2.1 w) z.2.2 (rate z.2.1 ‖z.2.2‖) δ

theorem Controlled.work (test : Controlled m rate δ L S t K b c φ d)
    (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel)
    (p : 0 ≤ T) (u : History T) (wind : ∀ s x, ‖D.val s x‖ ≤ H)
    (s : ℝ) (hs : |t-s| ≤ S) (w : Ray) (z : Phase) (nz : z.2.2 ≠ 0) (hz : ‖z.2.2‖ ≤ L) :
    ‖eval (Retarded.work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s z +
        eval (φ w) s z - rotation m rate δ b K t s w z‖ ≤
      |K (z.1-(t-s) • (w:Space))| * (workCost S q * size k p u H s * d z.2.2) := by
  have o := size_one k p u H s
  have h := (test.bound z.2.1 w _ nz hz).2.1
  have u₀ := norm_nonneg _ |>.trans h
  have r := force_size k p u (q:=q) pm wind z.2.1 s (z.1,z.2.2)
  have y := ((fderiv ℝ (normal m b z.2.1 w) z.2.2).le_opNorm _).trans
    (mul_le_mul h r (norm_nonneg _) u₀)
  rw [Real.norm_eq_abs] at y
  have a := test.residual z.2.1 w _ nz hz s hs z.1
  rw [Real.norm_eq_abs,eval,eval,Retarded.work,multiplier,rotation,mul_sub,sub_add_eq_add_sub,
    sub_right_comm]
  refine (abs_sub ..).trans (le_trans (b:=_ + |K (z.1-(t-s) • (w:Space))| *
    (|S| * (d z.2.2 * (‖q‖ * size k p u H s)))) (add_le_add a ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hs.trans (le_abs_self _)) y
      (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h₀ := le_mul_of_one_le_right (show 0 ≤ (3+|S|)*d z.2.2 by positivity) o
  unfold workCost
  linarith only [h₀]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
