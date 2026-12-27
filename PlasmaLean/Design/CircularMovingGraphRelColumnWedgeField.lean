/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointFieldLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionFields
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeightIntegral

/-! # Lipschitz extension of the charged electric field inside the front cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

/-- The free electric field is constant strictly between the two fronts. -/
theorem free_inside {H : ℝ → Space} {A B : Space}
    (h : ∀ z, H z = if z < 0 then A else B) {x : ℝ × ℝ} (j : |x.2| < x.1) :
    Line.electric H 0 x = Line.electric H 0 (1,0) := by
  have m : x.2 + -1*x.1 < 0 := by linarith [(abs_lt.mp j).2]
  have n : ¬x.2 + 1*x.1 < 0 := by linarith [(abs_lt.mp j).1]
  rw [step_electric h x,step_electric h (1,0)]
  norm_num [step,wave,m,n,show x.2 + -x.1 < 0 by linarith,show ¬x.2+x.1<0 by linarith]

def clamp {T : ℝ} (h : 0 ≤ T) (x : ℝ × ℝ) : ℝ × ℝ :=
  (projIcc 0 T h x.1,x.2)

theorem clamp_lip {T : ℝ} (h : 0 ≤ T) : LipschitzWith 1 (clamp h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have a := (LipschitzWith.projIcc h).dist_le_mul x.1 y.1
  rw [Subtype.dist_eq,NNReal.coe_one,one_mul] at a
  rw [Prod.dist_eq,Prod.dist_eq,NNReal.coe_one,one_mul]
  exact max_le_max a le_rfl

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

/-- The charged electric extension is defined also past the pulse ends
by freezing the driven field in time. -/
def star (i : Fin 6) (x : ℝ × ℝ) :=
  charges e i • (Line.electric H 0 (1,0) + (r.Y (clamp r.pt.le x)).1)

def trueForce (i : Fin 6) (x : ℝ × ℝ) (p : Space) :=
  force e (signalE r x) (signalB r x) i p

theorem star_eq (i : Fin 6) {x : ℝ × ℝ} (h : x.1 ∈ Icc 0 T) (j : |x.2| < x.1) :
    star r i x = charges e i • signalE r x := by
  obtain ⟨_,_,e⟩ := r.step
  rw [star,signalE,free_inside e j,clamp,projIcc_of_mem _ h]

theorem star_lip (i : Fin 6) : ∃ K : ℝ≥0, LipschitzWith K (star r i) := by
  obtain ⟨K,j⟩ := r.solution.lipschitz
  have d : LipschitzWith K (r.Y ∘ clamp r.pt.le) := by
    simpa only [mul_one] using j.comp (clamp_lip r.pt.le)
  refine ⟨‖charges e i‖₊ * K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm,star,star,← smul_sub,norm_smul,add_sub_add_left_eq_sub,
    NNReal.coe_mul,coe_nnNorm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_fst_le (r.Y (clamp r.pt.le x) - r.Y (clamp r.pt.le y))).trans
    (by rw [← dist_eq_norm]; exact d.dist_le_mul x y)) (norm_nonneg _)

theorem star_bound (i : Fin 6) (x : ℝ × ℝ) :
    ‖star r i x‖ ≤ ‖charges e i‖ * (D + drivenEnvelope e M P D T par) := by
  have hi : Line.Incident H D := by
    obtain ⟨_,_,hs⟩ := r.step
    refine ⟨?_,r.bd⟩
    rw [funext hs]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  rw [star,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (Kinetic.incident_bound hi _).1
    ((norm_fst_le _).trans (r.solution.controlled _ (projIcc 0 T r.pt.le x.1).property x.2)))

theorem true_bound (i : Fin 6) {x : ℝ × ℝ} (h : x.1 ∈ Icc 0 T) (p : Space) :
    ‖trueForce r i x p‖ ≤ 2 * (‖charges e i‖ * (D + drivenEnvelope e M P D T par)) := by
  obtain ⟨a,b⟩ := signal_bound r x.1 h x.2
  rw [trueForce,force,norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add a ((norm_cross_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound (masses_pos i) p)).trans b))))
    (norm_nonneg _))
  exact le_of_eq (by ring)

theorem radial (i : Fin 6) {x : ℝ × ℝ} (h : x.1 ∈ Icc 0 T) (j : |x.2| < x.1)
    (p : Space) : ⟪p,trueForce r i x p⟫ = ⟪p,star r i x⟫ := by
  have smul_cross (q : ℝ) (a b : Space) : cross (q • a) b = q • cross a b := by
    ext k; fin_cases k <;> simp [cross,crossProduct]
  rw [star_eq r i h j,trueForce,force,Average.V,smul_cross,Compensated.magnetic,
    real_inner_smul_right]

theorem force_eq (i : Fin 6) : ∀ᵐ x ∂Planar.slab T,
    chargeForce r i x = trueForce r i x := by
  filter_upwards [signal_eq r] with x h
  funext p
  rw [chargeForce,h.1,h.2]
  rfl

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
