/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeSetup

/-! # Estimate M23 on the physical wedge for one full-measure set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h : ℝ}

/-- The Lorentz force uses the pointwise bounded representatives of the
physical fields. It agrees with the Maxwell current formulas almost everywhere. -/
def operator (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (f : (ℝ × ℝ) × Space → ℝ) (x : ℝ × ℝ) (p : Space) :=
  fderiv ℝ f (x,p) ((1,Kinetic.velocity (i,p) 2),trueForce r i x p) +
    angle i ‖p‖ * AngleTest.lap (fun q => f (x,q)) p

namespace Setup

variable (s : Setup r i α R)

theorem bound {x : ℝ × ℝ} (t : x.1 ∈ Icc 0 T) (j : |x.2| < x.1)
    (p : 0 < ε) (q : ε ≤ 1) (n : 0 ≤ h) (a : h ≤ ε)
    (m : DifferentiableAt ℝ (blur (star r i) h) x)
    {y : Space} (l : 0 < ‖y‖) (v : ‖y‖ ≤ R) :
    |operator r i (s.zeta ε h) x y| ≤ 2 * s.cut.bound * w ε ‖y‖ := by
  have e := s.field_bound n (a.trans q) x
  let V := Kinetic.velocity (i,y) 2
  have nv : ‖((1:ℝ),V)‖ ≤ 1 := by simpa [V,Prod.norm_def] using normal_speed i y
  have d : ‖fderiv ℝ (blur (star r i) h) x (1,V)‖ ≤ s.B :=
    ((fderiv ℝ (blur (star r i) h) x).le_of_opNorm_le (s.field_deriv h x) _).trans
      (mul_le_of_le_one_right (zero_le_one.trans s.cut.big) nv)
  have g := (s.field_error n x).trans (mul_le_mul_of_nonneg_left a
    (zero_le_one.trans s.cut.big))
  have k : |⟪y,trueForce r i x y⟫ - ⟪y,blur (star r i) h x⟫| ≤ ‖y‖ * (s.B*ε) := by
    rw [radial r i t j,← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left g l.le)
  rw [operator,s.rate _ l]
  exact transport s.cut m l (v.trans s.cap) p (1,V) _ e
    ((true_bound r i t y).trans s.force) d k

/-- For positive smoothing radii the estimate holds at every interior
wedge point, including the terminal slice. -/
theorem smooth_bound {x : ℝ × ℝ} (t : x.1 ∈ Icc 0 T) (j : |x.2| < x.1)
    (p : 0 < ε) (q : ε ≤ 1) (n : 0 < h) (a : h ≤ ε)
    {y : Space} (l : 0 < ‖y‖) (v : ‖y‖ ≤ R) :
    |operator r i (s.zeta ε h) x y| ≤ 2 * s.cut.bound * w ε ‖y‖ :=
  s.bound t j p q n.le a ((blur_smooth s.lip n).differentiable (by simp) _) l v

include s in
theorem star_diff : ∀ᵐ x ∂Planar.slab T, DifferentiableAt ℝ (star r i) x := by
  have m : Planar.slab T ≤ volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact ae_mono m s.lip.ae_differentiableAt

/-- One null set works for all momenta, all weights and all smoothing radii,
including the actual limiting test at radius zero. -/
theorem actual : ∀ᵐ x ∂Planar.slab T, |x.2| < x.1 →
    ∀ {ε h : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ h → h ≤ ε →
      ∀ y : Space, 0 < ‖y‖ → ‖y‖ ≤ R →
        |applied r i (s.zeta ε h) x y| ≤ 2 * s.cut.bound * w ε ‖y‖ := by
  filter_upwards [s.star_diff,force_eq r i,Line.slab_interior T] with x d g t
  intro j ε h p q n a y l v
  have m : DifferentiableAt ℝ (blur (star r i) h) x := by
    rcases n.eq_or_lt with z|z
    · rwa [← z,blur_zero]
    exact (blur_smooth s.lip z).differentiable (by simp) x
  rw [applied,g]
  exact s.bound (Ioo_subset_Icc_self t) j p q n a m l v

end Setup

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
