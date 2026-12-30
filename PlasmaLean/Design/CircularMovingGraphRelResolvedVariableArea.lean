/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableZeroth

/-! # Restriction and triangle bounds for finite-device field budgets -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {V N : ℝ}

open MeteredRun
variable {T H : Set Space} {K L J : ℝ} {f g : Space → Space}

theorem area_bound (l : 0 < ℓ) (h : SquareBound T ℓ K f) :
    (∫ x in T, ‖f x‖^2) ≤ K*ℓ^2 :=
  ((div_le_iff₀ (pow_pos l 3)).mp h.2).trans_eq (by field_simp)

theorem area_int (h : SquareBound T ℓ K f) :
    IntegrableOn (fun x => ‖f x‖^2) T :=
  (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1

theorem area_restrict (l : 0 < ℓ) (h : SquareBound T ℓ K f) (s : H ⊆ T) :
    SquareBound H ℓ K f :=
  ⟨h.1.mono_measure (Measure.restrict_mono_set _ s),
   (div_le_div_of_nonneg_right
    (setIntegral_mono_set (area_int h) (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall s))
    (pow_pos l 3).le).trans h.2⟩

theorem area_mixed (l : 0 < ℓ) (h : SquareBound T ℓ K f) (u : SquareBound T ℓ J g) :
    (∫ x in T, ‖f x‖*‖g x‖) ≤ Real.sqrt K * Real.sqrt J * ℓ^2 := by
  have j : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have e := integral_mul_norm_le_Lp_mul_Lq (μ:=volume.restrict T) (f:=f) (g:=g)
    Real.HolderConjugate.two_two (by rw [j]; exact h.1) (by rw [j]; exact u.1)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at e
  have p : 0 ≤ K*ℓ^2 := (integral_nonneg (fun _ => sq_nonneg _)).trans (area_bound l h)
  have q : 0 ≤ J*ℓ^2 := (integral_nonneg (fun _ => sq_nonneg _)).trans (area_bound l u)
  have a := nonneg_of_mul_nonneg_left p (pow_pos l 2)
  have b := nonneg_of_mul_nonneg_left q (pow_pos l 2)
  refine e.trans ((mul_le_mul (Real.sqrt_le_sqrt (area_bound l h))
    (Real.sqrt_le_sqrt (area_bound l u)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul a,Real.sqrt_mul b,Real.sqrt_sq l.le]
  ring

theorem area_add (l : 0 < ℓ) (h : SquareBound T ℓ K f) (u : SquareBound T ℓ J g) :
    SquareBound T ℓ ((Real.sqrt K + Real.sqrt J)^2) (f+g) := by
  have w := h.1.add u.1
  have z : IntegrableOn (fun x => ‖(f+g) x‖^2) T :=
    (memLp_two_iff_integrable_sq_norm w.aestronglyMeasurable).mp w
  have b : IntegrableOn (fun x => ‖f x‖*‖g x‖) T := h.1.norm.integrable_mul u.1.norm
  have m := integral_mono z (((area_int h).add (b.const_mul 2)).add (area_int u)) (fun x => by
    simpa only [Pi.add_apply,add_sq,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (f x) (g x)) 2)
  simp only [Pi.add_apply] at m
  have e := integral_add ((area_int h).add (b.const_mul 2)) (area_int u)
  simp only [Pi.add_apply] at e
  rw [e,integral_add (area_int h) (b.const_mul 2),integral_const_mul] at m
  have p : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((integral_nonneg (fun _ => sq_nonneg _)).trans (area_bound l h)) (pow_pos l 2)
  have q : 0 ≤ J := nonneg_of_mul_nonneg_left
    ((integral_nonneg (fun _ => sq_nonneg _)).trans (area_bound l u)) (pow_pos l 2)
  refine ⟨w,(div_le_iff₀ (pow_pos l 3)).mpr (m.trans ((add_le_add (add_le_add (area_bound l h)
    (mul_le_mul_of_nonneg_left (area_mixed l h u) (by norm_num : (0:ℝ) ≤ 2))) (area_bound l u)).trans_eq ?_))⟩
  rw [add_sq (Real.sqrt K),Real.sq_sqrt p,Real.sq_sqrt q]
  field_simp

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
