/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyCone

/-! # A fixed time interval for the unmodified plasma equations -/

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
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

/-- One shrinking of the uniform existence interval suffices both
for finite propagation and for positivity of the physical density. -/
theorem window (gas : Gas μ p ρ γ) (o : IsOpen Ω) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (pt : 0 < T) (pc : 0 < C) :
    ∃ τ ∈ Ioo 0 T, ∀ (V : Space → Space) (u : ℝ → Profile Index),
      Solves (matrix μ p ρ γ (cutoff a r)) (initial a r V B) T u → UniformJets u T C →
      ∀ t ∈ Icc 0 τ, ∀ x ∈ ball a (3*R),
        |u t x den| ≤ 1/4 ∧ ((∀ y ∈ closedBall x R, V y = 0) → u t x = quiet B t x) := by
  have h := matrix_symm gas (cutoff a r).contDiff (cutoff a r).hasCompactSupport
  obtain ⟨c,d,j⟩ := Cone.uniform_cone h (isCompact_closedBall a (4*R)) pc
  let τ := min (T/2) (min (R/(c+1)) ((1/4)/C))
  have q : 0 < τ := by unfold τ; positivity
  have l : τ ≤ T/2 := min_le_left _ _
  have b : τ ≤ R/(c+1) := (min_le_right _ _).trans (min_le_left _ _)
  have y : τ ≤ (1/4)/C := (min_le_right _ _).trans (min_le_right _ _)
  have p := l.trans_lt (half_lt_self pt)
  have k := (closedBall_subset_closedBall (by linarith : 4*R ≤ 5*R)).trans m
  have e (x) (hx : x ∈ closedBall a (4*R)) : ContDiffAt ℝ 2 B x :=
    (side_analytic o s (k hx)).contDiffAt
  refine ⟨τ,⟨q,p⟩,?_⟩
  intro V u sol w t ht x hx
  have i : closedBall x R ⊆ closedBall a (4*R) := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hx
    linarith [dist_triangle z x a]
  constructor
  · have m : |t| < T := by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt p
    have g : |u t x den - initial a r V B x den| ≤ C*|t| :=
      w.displacement sol m den (w := []) (by simp) x
    have h₀ : initial a r V B x den = 0 := by
      rw [initial_eq a r V B (i (mem_closedBall_self r.le))]
      simp [launch,pack,den]
    rw [h₀,sub_zero,abs_of_nonneg ht.1,mul_comm] at g
    exact g.trans ((le_div_iff₀ pc).mp (ht.2.trans y))
  intro n
  have f (y) (hy : y ∈ closedBall x R) : initial a r V B y = quiet B 0 y := by
    rw [initial_eq a r V B (i hy),launch,n _ hy]
    rfl
  have g : c * t < R := by
    have v := (le_div_iff₀ (by positivity : 0 < c+1)).mp b
    nlinarith [mul_le_mul_of_nonneg_left ht.2 d]
  exact j (v := Function.uncurry (quiet B)) p sol w
    (fun z hz => quiet_regular (e _ hz.2) _)
    (fun z hz => quiet_at ((cutoff a r).one_of_mem_closedBall hz.2)
      (e _ hz.2) (s.curl _ (k hz.2)) _ _ _ _ _) i f t ht x (by simpa using g)

theorem local_velocity (r : 0 < R) (q : τ < T) (l : tsupport V ⊆ ball a R)
    (sol : Solves (matrix μ p ρ γ (cutoff a r)) (initial a r V B) T u)
    (w : ∀ t ∈ Icc 0 τ, ∀ x ∈ ball a (3*R),
      (∀ y ∈ closedBall x R, V y = 0) → u t x = quiet B t x) :
    LocalVelocity (ball a (3*R)) (closedBall a (2*R)) (Icc 0 τ) (U u) := by
  refine ⟨isOpen_ball,isCompact_closedBall _ _,closedBall_subset_ball (by linarith),?_,?_⟩
  · intro t ht x _
    exact smooth_U (sol.smooth _ (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt q) _)
  intro t ht x hx j
  have z (y) (hy : y ∈ closedBall x R) := image_eq_zero_of_notMem_tsupport
    (fun b => (Cone.between hx j hy).2 (l b))
  rw [U,w t ht x hx z]
  rfl

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
