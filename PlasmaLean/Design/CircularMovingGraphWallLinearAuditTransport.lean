/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditAdvection

/-! # Zero flux permits magnetic transport testing up to the sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric
variable {X Q : ShellL2 D} {w : L2box D ℝ} {φ : Space → ℝ}

theorem advect_mul {ψ : Space → ℝ} (q : ContDiff ℝ 1 ψ)
    (p : ContDiff ℝ 1 φ) (X R : ShellL2 D) (B : Space → Space) (y : Space) :
    advect B X R (ψ * φ) y = ψ y • advect B X R φ y +
      fderiv ℝ ψ y (B y) • φ y • X y := by
  simp only [advect,fderiv_mul (q.differentiable one_ne_zero y)
    (p.differentiable one_ne_zero y),Pi.mul_apply]
  change (ψ y * fderiv ℝ φ y (B y) + φ y * fderiv ℝ ψ y (B y)) • X y + _ = _
  module

theorem advect_extend (s : WallPath.Side D B) (c : Collar D B d)
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D) {R : ShellL2 D}
    (h : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ interior D →
      (∫ y in D, advect B X R φ y) = 0) (p : ContDiff ℝ 1 φ) :
    (∫ y in D, advect B X R φ y) = 0 := by
  obtain ⟨K,_,b⟩ := cut_derivative_bound c s
  let A (n : ℕ) := advect B X R (cut D d n * φ)
  have q (n : ℕ) := (cut_smooth c n).mul p
  let M := fun y => ‖advect B X R φ y‖ + K * ‖φ y • X y‖
  have m : Integrable M (volume.restrict D) :=
    (advect_int s X R p).norm.add ((scale_int (mem s.cp p.continuous) X).norm.const_mul K)

  have bound (n : ℕ) : ∀ᵐ y ∂volume.restrict D, ‖A n y‖ ≤ M y := by
    filter_upwards [ae] with y hy
    dsimp only [A,M]
    rw [advect_mul (cut_smooth c n) p]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact norm_smul_le _ _ |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) (cut_bound D d n y))
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (b n y hy) (norm_nonneg _))
  have t : ∀ᵐ y ∂volume.restrict D, Tendsto (fun n => A n y) atTop (𝓝 (advect B X R φ y)) := by
    filter_upwards [ae] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_eventually c hy] with n en
    dsimp only [A]
    rw [advect_mul (cut_smooth c n) p,en.eq_of_nhds,en.fderiv_eq]
    simp
  have lim := tendsto_integral_of_dominated_convergence M
    (fun n => (advect_int s X R (q n)).aestronglyMeasurable) m bound t
  have a (n : ℕ) : (∫ y in D, A n y) = 0 :=
    h _ (q n) ((tsupport_mul_subset_left).trans (cut_support c n))
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => (a n).symm)

theorem transport (s : WallPath.Side D B) (c : Collar D B d)
    (ae : ∀ᵐ y ∂volume.restrict D, y ∈ interior D)
    (h : ZeroGraph D B X) :
    ∃ (w : L2box D ℝ) (R : ShellL2 D), ∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
      green D X w φ = 0 ∧ (∫ y in D, advect B X R φ y) = 0 := by
  obtain ⟨w,Q,l,g⟩ := h
  obtain ⟨R,r⟩ := transport_field s X Q w
  exact ⟨w,R,fun φ p => ⟨g φ p,advect_extend s c ae
    (fun _ q t => advect_local s l g r q t) p⟩⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
