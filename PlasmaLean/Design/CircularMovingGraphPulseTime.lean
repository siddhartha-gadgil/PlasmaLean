/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulseScale
public import PlasmaLean.Design.CircularMovingGraphInteriorConfinement

/-! # Collisionless first-exit fractions up to times linear in field amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open Stress CoilControl Liouville
open scoped RealInnerProductSpace


open PhaseData

theorem scaled_exit {B : Space → Space} {U : Set Space} {a β L T δ : ℝ}
    (h : ExitBelow B U a β L T δ) : ExitBelow (L • B) U a β 1 T δ := by
  have eq : lorentz (a*1) (cartField (L • B)) = lorentz (a*L) (cartField B) := by
    funext x i
    fin_cases i <;> simp [lorentz,cartField] <;> ring
  unfold ExitBelow
  rw [eq]
  exact h

theorem linear_exit {ι : Type} [Finite ι] {B : Space → Space} {U : ι → Set Space}
    {a β : ι → ℝ} {δ : ℝ} (cells : ∀ i, ThermalExit B (U i))
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, 0 < β i) (pd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ i,
      ExitBelow (L • B) (U i) (a i) (β i) 1 (c*L) δ := by
  choose K pos go using fun i => cells i _ _ (ha i) (hb i)
  obtain ⟨M,bound⟩ := (Set.finite_range K).bddAbove
  let D := max 1 M
  have pm : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let c := δ/(2*D)
  have pc : 0 < c := by unfold c; positivity
  refine ⟨c,pc,?_⟩
  filter_upwards [eventually_gt_atTop (1/c)] with L hL i
  have pl : 0 < L := lt_trans (by positivity) hL
  obtain ⟨φ,st,ode,bij,est⟩ := go i L pl
  apply scaled_exit
  refine ⟨φ,st,ode,bij,?_⟩
  intro H ph ht en
  refine ⟨(est H ph en).1,lt_of_le_of_lt (est H ph en).2 ?_⟩
  have cap : K i ≤ D := (bound (mem_range_self i)).trans (le_max_right _ _)
  have lt := (div_lt_iff₀' pc).mp hL
  have h : D * (2*c) = δ := by unfold c; field_simp
  rw [div_lt_iff₀ pl]
  calc
    _ ≤ D * (1+H) := mul_le_mul_of_nonneg_right cap (by positivity)
    _ < D * (2*c*L) := mul_lt_mul_of_pos_left (by linarith) pm
    _ = _ := by rw [← mul_assoc,h]

end Persist
end PlasmaLean.Circular.Construction.Flow
