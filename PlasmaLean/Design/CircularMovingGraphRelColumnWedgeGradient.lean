/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeProbe

/-! # A logarithmic momentum gradient bound for the corrected test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge

variable {α B ε : ℝ} {p : Space} {x : ℝ × ℝ} {F : ℝ × ℝ → Space}
    (a : Corrector α B)

def ceiling := a.C * B + 3*a.C

theorem ceiling_bound : B ≤ ceiling a := by
  unfold ceiling
  nlinarith [a.big,a.dominates]

theorem ceiling_large : 1 ≤ ceiling a := a.big.trans (ceiling_bound a)

theorem coefficients (ε : ℝ) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) :
    DifferentiableAt ℝ (Compensated.k ε a.H) ‖p‖ ∧
      |Compensated.k ε a.H ‖p‖| ≤ ceiling a ∧
      |deriv (Compensated.k ε a.H) ‖p‖| ≤ ceiling a := by
  obtain ⟨d,b,c⟩ := a.coeff ε l u
  have m := a.positive
  have h := zero_lt_one.trans_le a.big
  exact ⟨d,b.trans ((mul_le_mul_of_nonneg_left u m.le).trans
    (le_add_of_nonneg_right (by positivity))),c.trans (le_add_of_nonneg_left (by positivity))⟩

theorem probe_at (ε : ℝ) (F : ℝ × ℝ → Space) (x : ℝ × ℝ) :
    (fun y => probe a ε F (x,y)) = Compensated.test ε a.H (F x) := rfl

theorem gradient_point (e : ‖F x‖ ≤ B) (ε : ℝ) (l : 0 < ‖p‖) (u : ‖p‖ ≤ B) :
    ‖fderiv ℝ (fun y => probe a ε F (x,y)) p‖ ≤
      Compensated.cost (ceiling a) * Compensated.envelope ε ‖p‖ := by
  obtain ⟨d,b,c⟩ := coefficients a ε l u
  rw [probe_at]
  exact Compensated.gradient_bound (H:=a.H) (E:=F x) (ε:=ε) l (u.trans (ceiling_bound a)) d b c
    (e.trans (ceiling_bound a)) (ceiling_large a) (a.small_g ε e p)

def gradientConstant := Compensated.cost (ceiling a) * surface * (1 + B + log (1+B^2)/2)

theorem gradientConstant_nonneg : 0 ≤ gradientConstant a := by
  have c := zero_lt_one.trans_le (ceiling_large a)
  have b := zero_lt_one.trans_le a.big
  have l := log_nonneg (le_add_of_nonneg_right (sq_nonneg B) : 1 ≤ 1+B^2)
  have s := surface_nonneg
  unfold gradientConstant Compensated.cost
  positivity

/-- A bounded discrepancy can be inserted without changing the logarithmic
dependence on the weight scale. The estimate is uniform on every smaller ball. -/
theorem gradient_weighted {R M : ℝ} {m : Space → ℝ} (r : R ≤ B) (e : ‖F x‖ ≤ B)
    (q : 0 < ε) (j : ε ≤ 1) (n : 0 ≤ M) (f : Measurable m) (b : ∀ y, m y ∈ Icc 0 M) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z => probe a ε F (x,z)) y‖ * m y)
      (ball (0:Space) R) ∧
    (∫ y in ball (0:Space) R, ‖fderiv ℝ (fun z => probe a ε F (x,z)) y‖ * m y) ≤
      gradientConstant a * M * (1+log (1/ε)) := by
  have cb := ceiling_bound a
  have c := zero_lt_one.trans_le (ceiling_large a)
  have v := zero_lt_one.trans_le a.big
  obtain ⟨i,h⟩ := Compensated.integrated (H:=a.H) q v.le cb (e.trans cb)
    (ceiling_large a) n f b (fun y l t => by
      obtain ⟨d,g,w⟩ := coefficients a ε l t.le
      exact ⟨d,g,w,a.small_g _ e _⟩)
  have m : ball (0:Space) R ⊆ ball 0 B := ball_subset_ball r
  refine ⟨i.mono_set m,(setIntegral_mono_set i (ae_of_all _ fun y =>
    mul_nonneg (norm_nonneg _) (b y).1) (Eventually.of_forall m)).trans (h.trans ?_)⟩
  have l := log_nonneg (le_add_of_nonneg_right (sq_nonneg B) : 1 ≤ 1+B^2)
  have u := log_le_log (by positivity : 0 < ε^2+B^2)
    (show ε^2+B^2 ≤ 1+B^2 by nlinarith)
  have z := log_nonneg ((one_le_div q).mpr j)
  have k : B + log (ε^2+B^2)/2 - log ε ≤
      (1+B+log (1+B^2)/2)*(1+log (1/ε)) := by
    rw [log_div one_ne_zero q.ne',log_one,zero_sub] at z ⊢
    nlinarith [mul_nonneg (show 0 ≤ B+log (1+B^2)/2 by positivity) z]
  have pc : 0 ≤ Compensated.cost (ceiling a) := by unfold Compensated.cost; positivity
  unfold gradientConstant surface
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by positivity))
    (by positivity)).trans_eq (by ring)

theorem gradient {R : ℝ} (r : R ≤ B) (e : ‖F x‖ ≤ B) (q : 0 < ε) (j : ε ≤ 1) :
    IntegrableOn (fun y => ‖fderiv ℝ (fun z => probe a ε F (x,z)) y‖) (ball (0:Space) R) ∧
    (∫ y in ball (0:Space) R, ‖fderiv ℝ (fun z => probe a ε F (x,z)) y‖) ≤
      gradientConstant a * (1+log (1/ε)) := by
  simpa only [mul_one] using gradient_weighted a r e q j zero_le_one measurable_const
    (m:=fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

end Wedge
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
