/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceArea
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceVariation

/-! # Uniform estimates up to the vacuum edge -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}
variable {a : Face b d g A B p}


/-- The field is supported in the closed layer. It is controlled by
the surface mass and the *local volume fraction*, even where the latter
is flat at the vacuum boundary. The derivative is an operator norm
in the reference coordinates. -/
structure Estimates (b : Surface O) (r K : ℝ) (V : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ V
  compact : HasCompactSupport V
  off : ∀ x ∉ cthickening r (frontier O), V x = 0
  relative : ∀ x, ‖V x‖ ≤ K * (r * mass r (areaMeasure b) x + fraction r O x)
  area : ∀ x, mass r (areaMeasure b) x ≤ K/r
  derivative : ∀ x, ‖fderiv ℝ V x‖ ≤ K/r

theorem Estimates.uniform {V : Space → Space} (e : Estimates b r K V)
    (h : 0 < r) (k : 0 < K) (x : Space) :
    ‖V x‖ ≤ K * (K+1) := by
  have j : r * mass r (areaMeasure b) x ≤ K := by
    rw [mul_comm]
    exact (le_div_iff₀ h).mp (e.area x)
  exact (e.relative x).trans (mul_le_mul_of_nonneg_left (add_le_add j (range h O x).2) k.le)

theorem Face.estimates (a : Face b d g A B p) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ M ≥ C,
      Estimates b r M (force b d g A B p r) := by
  obtain ⟨δ,J,t,j,f⟩ := a.level.area_estimate
  obtain ⟨K,c⟩ := a.control
  let L := 4*J*constant K+2*K*kernelL1
  have k := c.pos
  refine ⟨δ/2,max (max K (coefficient K)) (max (kernelTop*J) L),
    half_pos t,lt_max_of_lt_left (lt_max_of_lt_left k),?_⟩
  intro r h M hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨d,e⟩ := max_le_iff.mp h₁
  obtain ⟨i,l⟩ := max_le_iff.mp h₂
  refine ⟨a.regular h.1,a.support h.1,fun _ => a.off h.1,c.relative h.1 e d,?_,?_⟩
  · intro x
    exact (mass_bound h.1 (f r ⟨h.1,by linarith [h.2]⟩ x)).trans
      (div_le_div_of_nonneg_right i h.1.le)
  intro x
  apply norm_fderiv_le_of_lip' ℝ (div_nonneg (k.le.trans d) h.1.le)
  filter_upwards [ball_mem_nhds x h.1] with y hy
  have w : ‖y-x‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
  exact (c.change h.1 w (f (2*r) ⟨by linarith [h.1],by linarith [h.2]⟩ y)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l h.1.le) (norm_nonneg _))

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
