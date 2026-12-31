/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelled
public import PlasmaLean.Design.CircularMovingGraphInteriorPolar

/-! # Transport of the two winding numbers under relabeling and small motion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

variable {R z A c : ℝ → ℝ → ℝ} {Z : Label}

def changeLabel (R : ℝ → ℝ → ℝ) (Z : Label) (a u : ℝ) := R (Z (a,u)) u

theorem Normalized.pull (n : Normalized R z) (cz : Continuous Z)
    (px : ∀ a u, Z (a + 2 * π, u) = Z (a, u) + 2 * π)
    (pu : ∀ a u, Z (a, u + 2 * π) = Z (a, u)) :
    Normalized (changeLabel R Z) (changeLabel z Z) := by
  obtain ⟨Θ,h⟩ := n
  refine ⟨changeLabel Θ Z,PoloidalAngle.ofConst
    (h.continuous.comp (cz.prodMk continuous_snd)) (fun x y => h.polar _ _) ?_ ?_⟩
  · intro a u
    unfold changeLabel
    rw [px,h.wind_θ]
  · intro a u
    unfold changeLabel
    rw [pu,h.wind_φ]

theorem square_cyl (x y u v t : ℝ) :
    ‖cylPoint x t y - cylPoint u t v‖^2 = (x-u)^2 + (y-v)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_succ,cylPoint]
  nlinarith only [congrArg (fun z : ℝ => (x-u)^2*z) (Real.sin_sq_add_cos_sq t)]

/-- A normalized reference stays a positive distance from its axis.
Compactness gives a single clearance valid for all labels. -/
theorem torus_clearance {p : Poly} {ι : ℝ} (ref : IrrationalTorus p R z ι) :
    ∃ a : ℝ, 0 < a ∧ ∀ q, a ≤ torusRadius R z q := by
  have cp := (ref.2.1 1 one_pos).isCompact_range_torusMap
  obtain ⟨_,⟨⟨x,t⟩,rfl⟩,low⟩ := cp.exists_isMinOn (range_nonempty _)
    (Metric.continuous_infDist_pt (s := mirrorAxis)).continuousOn
  refine ⟨torusRadius R z (x,t),?_,fun q => low (mem_range_self q)⟩
  obtain ⟨Θ,lab⟩ := ref.2.2.2.2.2.2.1
  obtain ⟨r,pr,rx,rz⟩ := lab.polar x t
  rw [sub_zero] at rz
  rw [radius_eq ref,rx,rz,mul_pow,mul_pow,← mul_add,add_comm (cos _ ^ 2),
    sin_sq_add_cos_sq,mul_one,sqrt_sq pr.le]
  exact pr

/-- A bound on positions alone preserves both winding numbers. The two
parametrizations use the same azimuth, so the meridional distance equals
the ambient distance. No choice of enclosing side enters this estimate. -/
theorem normalized_position {p : Poly} {ι x a : ℝ} {G : Space → Space}
    (ref : IrrationalTorus p R z ι) (pa : 0 < a)
    (clearance : ∀ q, a ≤ torusRadius R z q)
    (cz : Continuous Z) (px : ∀ a u, Z (a + 2 * π, u) = Z (a, u) + 2 * π)
    (pu : ∀ a u, Z (a, u + 2 * π) = Z (a, u))
    (tor : FieldTorus G A c x)
    (near : ∀ q, ‖torusMap A c q - (torusMap R z ∘ relabel Z) q‖ ≤ a / 2) :
    Normalized A c := by
  obtain ⟨Θ,lab⟩ := Normalized.pull (R := R) (z := z) ref.2.2.2.2.2.2.1 cz px pu
  apply transfer_polar tor lab
  intro b t
  let y := Z (b,t)
  have hr := clearance (y,t)
  rw [radius_eq ref] at hr
  have hi := (Real.le_sqrt pa.le (by positivity)).mp hr
  have lo := pow_le_pow_left₀ (norm_nonneg _) (near (b,t)) 2
  change ‖cylPoint (A b t) t (c b t) - cylPoint (R y t) t (z y t)‖^2 ≤ _ at lo
  rw [square_cyl] at lo
  change 0 < (A b t-1)*(R y t-1)+c b t*z y t
  nlinarith only [hi,lo,sq_pos_of_pos pa,sq_nonneg (A b t-1),sq_nonneg (c b t)]

/-- The enclosing-shell construction gives a stronger motion estimate
and a tube in the reference core, which suffice for position control. -/
theorem normalized_motion {p : Poly} {ι x a : ℝ} {G : Space → Space}
    (ref : IrrationalTorus p R z ι) (pa : 0 < a)
    (inner : {w | infDist w mirrorAxis < a} ⊆ core R z)
    (cz : Continuous Z) (px : ∀ a u, Z (a + 2 * π, u) = Z (a, u) + 2 * π)
    (pu : ∀ a u, Z (a, u + 2 * π) = Z (a, u))
    (tor : FieldTorus G A c x)
    (near : C1Move (torusMap R z ∘ relabel Z) (torusMap A c) (a / 2)) :
    Normalized A c := by
  refine normalized_position ref pa ?_ cz px pu tor (fun q => (near q).1)
  intro q
  by_contra! lt
  have u := inner (show torusMap R z q ∈ {w | infDist w mirrorAxis < a} from lt)
  exact (pathComponentIn_subset u) (mem_range_self _)

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
