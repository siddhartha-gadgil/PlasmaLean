/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallOuterShellEndpoints

/-! # Preservation of mass under coefficientwise convergence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology

theorem limit_mass {α : Type} {l : Filter α} [l.NeBot] {f : α → FaceMode → ℂ}
    {g : FaceMode → ℂ} {B : ℝ} (pb : 0 ≤ B) (mass : ∀ n, HasSum (fun k => ‖f n k‖^2) 1)
    (x : ∀ n, ModeTests (fun k => k.1 * f n k) B)
    (y : ∀ n, ModeTests (fun k => k.2 * f n k) B)
    (lim : ∀ k, Tendsto (fun n => f n k) l (𝓝 (g k))) :
    HasSum (fun k => ‖g k‖^2) 1 := by
  change Tendsto (fun S : Finset FaceMode => ∑ k ∈ S, ‖g k‖^2) atTop (𝓝 1)
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  let R := (2+2*B)/ε
  have pr : 0 < R := by unfold R; positivity
  obtain ⟨S,cut⟩ := finite_cut R
  filter_upwards [eventually_ge_atTop S] with T sub
  have sums : Tendsto (fun n => ∑ k ∈ T, ‖f n k‖^2) l (𝓝 (∑ k ∈ T, ‖g k‖^2)) :=
    tendsto_finsetSum T (fun k _ => (lim k).norm.pow 2)
  have upper : (∑ k ∈ T, ‖g k‖^2) ≤ 1 := by
    apply le_of_tendsto sums
    filter_upwards with n
    exact ((mass n).summable.sum_le_tsum T (fun k _ => sq_nonneg _)).trans_eq (mass n).tsum_eq
  have lower : R*1 ≤ 1 + 2*B + R * ∑ k ∈ T, ‖g k‖^2 := by
    apply ge_of_tendsto (tendsto_const_nhds.add (sums.const_mul R))
    filter_upwards with n
    exact cut_bound pr pb (mass n) (x n) (y n) (S := T) fun k hk =>
      cut k (fun h => hk (sub h))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr upper)]
  apply lt_of_mul_lt_mul_left _ pr.le
  rw [show R * ε = 2+2*B from div_mul_cancel₀ _ pe.ne']
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
