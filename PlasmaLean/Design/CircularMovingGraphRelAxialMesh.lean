/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialAngle

/-! # Linear-size meshes for a fixed meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


theorem meridian_mesh {d : ℝ} (h : 1 ≤ d) :
    ∃ (n : ℕ) (u : Fin n → ℝ), (n:ℝ) ≤ (2*π+1)*d ∧
      ∀ x ∈ Icc 0 (2*π), ∃ i, u i ∈ Icc 0 (2*π) ∧ d * dist x (u i) ≤ 1 := by
  let n := ⌊2*π*d⌋₊ + 1
  let u (i : Fin n) : ℝ := i.val / d
  have pd : 0 < d := lt_of_lt_of_le zero_lt_one h
  refine ⟨n,u,?_,?_⟩
  · simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*π*d by positivity)]
  intro x hx
  let i : Fin n := ⟨⌊x*d⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hx.2 pd.le))⟩
  have l : u i ≤ x := (div_le_iff₀ pd).mpr (Nat.floor_le (mul_nonneg hx.1 pd.le))
  refine ⟨i,⟨by unfold u; positivity,l.trans hx.2⟩,?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l),mul_sub,show d * u i = (i.val:ℝ)
    by unfold u; field_simp]
  have t : x*d < (i.val:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

variable {κ : ℝ≥0} {ρ d φ : ℝ}

/-- The prefactor depends on the reference shape and the distance
travelled over the collar. It is uniform in the meridian and dilation. -/
def spanCost (κ : ℝ≥0) (ρ h : ℝ) : ℝ :=
  h + (κ:ℝ) * (1 + π/2 / ρ * (1+h))

theorem spanCost_pos (κ : ℝ≥0) (p : 0 < ρ) {h : ℝ} (e : 0 < h) :
    0 < spanCost κ ρ h := by unfold spanCost; positivity

theorem meridian_dist {F : Plane → Space} {q : Plane} {h : ℝ} {z : Space}
    (p : 0 < ρ) (pd : 0 < d) (ph : 0 < h) (f : φ ∈ Icc 0 π)
    (l : LipschitzOnWith κ F (Icc 0 (2*π) ×ˢ Icc 0 (2*π)))
    (a : q ∈ Icc 0 (2*π) ×ˢ Icc 0 (2*π))
    (e : transverse φ (F q) ^ 2 = r2 (F q) * sin (q.2-φ) ^ 2)
    (r : ρ ≤ √(r2 (F q))) (u : dist z (d • F q) ≤ h)
    {v : ℝ} (m : v ∈ Icc 0 (2*π)) (t : d * dist q.1 v ≤ 1) :
    ∃ i, dist z (d • F (v,meridians φ i)) ≤ spanCost κ ρ h * (1 + |transverse φ z|) := by
  obtain ⟨i,mi,hi⟩ := meridian_near f a.2
  have s : |transverse φ (F q)| = √(r2 (F q)) * |sin (q.2-φ)| := by
    rw [← Real.sqrt_sq_eq_abs,e,Real.sqrt_mul (show 0 ≤ r2 (F q) by unfold r2; positivity),
      Real.sqrt_sq_eq_abs]
  have b := (transverse_bound φ z (d • F q)).trans (add_le_add_right u _)
  rw [transverse_scale,abs_mul,abs_of_pos pd,s,← mul_assoc] at b
  have y : d * dist q.2 (meridians φ i) ≤ π/2 / ρ * (|transverse φ z| + h) := by
    refine (mul_le_mul_of_nonneg_left hi pd.le).trans ?_
    rw [div_mul_eq_mul_div (π/2) ρ,le_div_iff₀ p]
    have g := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r pd.le)
      (abs_nonneg (sin (q.2-φ)))).trans b
    exact (show _ = π/2 * (d*ρ*|sin (q.2-φ)|) by ring).le.trans
      (mul_le_mul_of_nonneg_left g pi_div_two_pos.le)
  have c : d * dist q (v,meridians φ i) ≤ 1 + π/2 / ρ * (|transverse φ z| + h) := by
    rw [Prod.dist_eq,mul_max_of_nonneg _ _ pd.le]
    exact max_le (t.trans (le_add_of_nonneg_right (by positivity)))
      (y.trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨i,(dist_triangle _ (d • F q) _).trans ?_⟩
  rw [dist_smul₀,Real.norm_of_nonneg pd.le]
  have g := l.dist_le_mul _ a _ (show (v,meridians φ i) ∈ Icc 0 (2*π) ×ˢ Icc 0 (2*π)
    from ⟨m,mi⟩)
  refine (add_le_add u (mul_le_mul_of_nonneg_left g pd.le)).trans ?_
  rw [mul_left_comm d]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left c κ.coe_nonneg) h).trans ?_
  unfold spanCost
  have u₀ : 0 ≤ (h + (κ:ℝ) * (1 + π/2 / ρ * h)) * |transverse φ z| := by positivity
  linarith only [u₀,show 0 ≤ (κ:ℝ) * (π/2 / ρ) by positivity]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
