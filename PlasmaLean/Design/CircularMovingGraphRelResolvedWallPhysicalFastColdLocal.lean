/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdSplit

/-! # Fixed-radius conditions on the normal and jump variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

open Forms
variable {O : Set Space} {b : Surface O} {d f : Space → ℝ} {t ξ : ℝ}

/-- A condition restricted to pairs within a common averaging ball. -/
def Coherent (O : Set Space) (d : Space → ℝ) (r t : ℝ) : Prop :=
  ∀ z : Space, ∀ w ∈ frontier O, w ∈ ball z r →
    ∀ y ∈ frontier O, y ∈ ball z r → t ≤ ⟪gradient d w,gradient d y⟫

def Oscillation (O : Set Space) (f : Space → ℝ) (r ξ : ℝ) : Prop :=
  ∀ z : Space, ∀ w ∈ frontier O, w ∈ ball z r →
    ∀ y ∈ ball z r, f w ≤ f y + ξ

/-- Only the squared jump on the boundary and its pressure-weighted
convolution are relevant. A local modulus suffices to bound the difference. -/
theorem Oscillation.scalar_le (m : Oscillation O f r ξ) (s : Squared f)
    (p : 0 < r) {z w : Space} (hw : w ∈ frontier O) (i : w ∈ ball z r) :
    f w ≤ scalar r f z + ξ := by
  obtain ⟨M,_,a⟩ := s.uniform
  have j := integral_mono ((Mollifier.shift p z).const_mul (f w - ξ))
    ((a M le_rfl).integrable p z) (show (fun y => (f w - ξ) * Mollifier.density r (z-y))
      ≤ (fun y => f y * Mollifier.density r (z-y)) from by
      intro y
      by_cases l : y ∈ ball z r
      · exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (m z w hw i y l))
          (Mollifier.nonneg p _)
      simp only [Mollifier.zero p (show r ≤ ‖z-y‖ by
        rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt l),mul_zero,le_refl])
  rw [integral_const_mul,integral_sub_left_eq_self,probability p,mul_one] at j
  exact sub_le_iff_le_add.mp j

theorem Coherent.bound (n : Coherent O d r t) (l : Level b d) (p : 0 < r)
    {z w : Space} (hw : w ∈ frontier O) (i : w ∈ ball z r) :
    t * mass r (areaMeasure b) z ≤ ‖gradient (fraction r O) z‖ := by
  have k := weighed (μ:=areaMeasure b) p l.normal_continuous z
  have g := real_inner_le_norm (gradient d w) (gradient (fraction r O) z)
  rw [sheet_unit l hw,one_mul] at g
  refine le_trans ?_ g
  rw [gradient_fraction l p z,sheetCurrent,← integral_inner k,mass,Mollifier.average,
    ← integral_const_mul]
  refine integral_mono_ae ((integrable_shift (Mollifier.smooth r).continuous
    (Mollifier.compact p) z).const_mul t) (k.const_inner _) ?_
  filter_upwards [l.support] with y hy
  change t * Mollifier.density r (z-y) ≤
    ⟪gradient d w,Mollifier.density r (z-y) • gradient d y⟫
  rw [real_inner_smul_right,mul_comm t]
  by_cases a : y ∈ ball z r
  · exact mul_le_mul_of_nonneg_left (n z w hw i y hy a) (Mollifier.nonneg p _)
  rw [Mollifier.zero p (show r ≤ ‖z-y‖ by
    rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt a),zero_mul,zero_mul]


theorem normal_lipschitz (l : Level b d) {L : ℝ} (pl : 0 ≤ L)
    (m : ∀ w ∈ frontier O, ∀ y ∈ frontier O, ‖gradient d w - gradient d y‖ ≤ L * ‖w-y‖)
    (h : t ≤ 1 - 2 * (L*r)^2) : Coherent O d r t := by
  intro z w hw a y hy c
  have i : ‖w-y‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle w z y).trans (by
      rw [dist_comm z y]; linarith only [mem_ball.mp a,mem_ball.mp c])
  have j := pow_le_pow_left₀ (norm_nonneg _)
    ((m w hw y hy).trans (mul_le_mul_of_nonneg_left i pl)) 2
  rw [norm_sub_sq_real,sheet_unit l hw,sheet_unit l hy] at j
  linarith only [j,h]

theorem jump_lipschitz {L : ℝ} (pl : 0 ≤ L)
    (m : ∀ x y : Space, ‖f x - f y‖ ≤ L * ‖x-y‖)
    (h : 2 * L*r ≤ ξ) : Oscillation O f r ξ := by
  intro z w _ a y c
  have i : ‖w-y‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle w z y).trans (by
      rw [dist_comm z y]; linarith only [mem_ball.mp a,mem_ball.mp c])
  have j := ((le_abs_self _).trans (m w y)).trans (mul_le_mul_of_nonneg_left i pl)
  linarith only [j,h]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
