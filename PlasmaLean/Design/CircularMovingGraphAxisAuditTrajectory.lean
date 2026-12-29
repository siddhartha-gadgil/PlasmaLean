/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditTurns

/-! # The actual field-line parametrization of an invariant torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

open Fields.VacuumBoozer
open scoped RealInnerProductSpace

variable {B : Space → Space} {V : Set Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

/-- Azimuthal angular velocity, with its sign. -/
def speed (B : Space → Space) (x : Space) := ⟪toroidal x,B x⟫

/-- The line of slope ι parametrised by azimuthal displacement. -/
def arc (R z : ℝ → ℝ → ℝ) (ι θ φ t : ℝ) :=
  torusMap R z (θ + t*ι,φ + t)

theorem arc_zero (R z : ℝ → ℝ → ℝ) (ι θ φ : ℝ) :
    arc R z ι θ φ 0 = torusMap R z (θ,φ) := by simp [arc]

theorem arc_deriv (h : FieldTorus B R z ι) (θ φ t : ℝ) :
    HasDerivAt (arc R z ι θ φ)
      ((speed B (arc R z ι θ φ t))⁻¹ • B (arc R z ι θ φ t)) t := by
  obtain ⟨c,hc⟩ := h.flow (θ + t*ι) (φ+t)
  have d : HasDerivAt (arc R z ι θ φ) (c • B (arc R z ι θ φ t)) t := by
    have a := HasDerivAt.comp_sub_const t t (by simpa using hc)
    convert a using 1
    funext s
    rw [show θ + t*ι + (s-t)*ι = θ + s*ι by ring,show φ + t + (s-t) = φ + s by ring]
    rfl
    rfl
  have a := inner_toroidal_of_hasDerivAt (ρ := fun t => R (θ + t*ι) (φ+t))
    (ζ := fun t => z (θ + t*ι) (φ+t)) d ((hasDerivAt_id' t).const_add φ) (h.R_pos _ _)
  rw [inner_smul_right] at a
  rw [eq_inv_of_mul_eq_one_left a] at d
  exact d

/-- Physical time covers all azimuths in both time directions. -/
theorem trajectory (h : FieldTorus B R z ι) (cb : ContinuousOn B (range (torusMap R z)))
    (θ φ : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ Advances u (speed B (torusMap R z (θ,φ))) ∧
      (∀ t, HasDerivAt u (speed B (arc R z ι θ φ (u t))) t) ∧
      IsFieldLine B (arc R z ι θ φ ∘ u) := by
  let g := arc R z ι θ φ
  let w := speed B ∘ g
  have mem (t) : g t ∈ range (torusMap R z) := mem_range_self _
  have ne (t) : w t ≠ 0 := h.toroidalComp_ne_zero _ _
  have cu : ContinuousOn (speed B) (range (torusMap R z)) :=
    (toroidal_vacuum.contDiffOn.continuousOn.mono fun _ m => h.axis_dist_pos m).inner cb
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (arc_deriv h θ φ t).continuousAt
  obtain ⟨M,bd⟩ := h.isCompact_range_torusMap.exists_bound_of_continuousOn cu
  have bound (t) : |w t| ≤ M := by simpa [w] using bd _ (mem t)
  obtain ⟨u,z₀,d,a⟩ := signed_clock (cu.comp_continuous cg mem) ne bound
  have eq : w 0 = speed B (torusMap R z (θ,φ)) := by simp [w,g,arc_zero]
  refine ⟨u,z₀,eq ▸ a,d,?_⟩
  intro t
  have hdu := (arc_deriv h θ φ (u t)).scomp t (d t)
  change HasDerivAt (g ∘ u) (w (u t) • ((w (u t))⁻¹ • B (g (u t)))) t at hdu
  rw [smul_inv_smul₀ (ne _)] at hdu
  exact hdu

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
