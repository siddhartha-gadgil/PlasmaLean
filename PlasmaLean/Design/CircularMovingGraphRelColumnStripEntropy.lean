/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnStripUniform

/-! # Two-point transport cost of a moving planar front -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T σ η L R M P C : ℝ} {U : ℝ → Y → ℝ} {ρ r : Space → ℝ}

/-- Both admissible floors. The singular choice is interpreted with Lean's zero reciprocal. -/
def FloorChoice (r : Space → ℝ) := r = (fun _ => 1) ∨ r = (fun p => ‖p‖)

def charge (P η : ℝ) (ρ : Space → ℝ) (U : ℝ → Y → ℝ) (r : Space → ℝ) (z : Pair) :=
  if ‖z.2.1.2‖ < P then Change.strip η (left z).1 *
    (beta z.2.1.1 * ρ z.2.1.2 / η * phi (r z.2.1.2) (increment η (U z.1) z.2) *
      kernel η z) else 0

theorem charge_bound (p : 0 < η) (v : Measurable ρ) (n : ∀ x, 0 ≤ ρ x)
    (u : Measurable (Function.uncurry U)) (h : FloorChoice r)
    (b : Bound T C (joint P η ρ U)) : Bound T C (charge P η ρ U r) := by
  have a : Measurable r := by rcases h with e|e <;> rw [e] <;> fun_prop
  refine b.mono ?_ ?_ ?_ le_rfl
  · have j : Measurable (Change.strip η) :=
      Measurable.ite ((measurableSet_le (by fun_prop : Measurable (fun x : ℝ × ℝ => |x.2-x.1|)) (measurable_const (a:=η))).union
        (measurableSet_le (by fun_prop : Measurable (fun x : ℝ × ℝ => |x.2+x.1|)) (measurable_const (a:=η)))) measurable_const measurable_const
    have q : Measurable (kernel η) := (J_meas η).comp (by fun_prop : Measurable (fun z : Pair => z.2.2-z.2.1))
    have l := beta_smooth.continuous.measurable
    have i : Measurable (fun z : Pair => U z.1 z.2.1) :=
      u.comp (by fun_prop : Measurable (fun z : Pair => (z.1,z.2.1)))
    have o : Measurable (fun z : Pair => U z.1 z.2.2) :=
      u.comp (by fun_prop : Measurable (fun z : Pair => (z.1,z.2.2)))
    unfold charge left phi increment
    exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  · intro z
    have := strip_nonneg η (left z).1
    have := beta_pos z.2.1.1
    have := n z.2.1.2
    have : 0 ≤ kernel η z := J_pos _ _
    unfold charge phi
    split <;> positivity
  intro z
  have := beta_pos z.2.1.1
  have := n z.2.1.2
  have : 0 ≤ kernel η z := J_pos _ _
  have := strip_nonneg η (left z).1
  unfold charge joint base
  split
  · have e : |(r z.2.1.2)⁻¹| ≤ 1 + 1 / ‖z.2.1.2‖ := by
      rcases h with k | k
      · simp only [k,inv_one,abs_one]; exact le_add_of_nonneg_right (by positivity)
      simp only [k,one_div,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact le_add_of_nonneg_left zero_le_one
    gcongr
    exact (phi_le _ _).trans (by unfold cost; rw [add_assoc]; gcongr)
  simp

theorem entropy (u : Measurable (Function.uncurry U)) (h : FloorChoice r)
    (b : Uniform T (fun η ρ => joint P η ρ U)) :
    Uniform T (fun η ρ => charge P η ρ U r) := by
  obtain ⟨c,C,p,q,j,k⟩ := b
  exact ⟨c,C,p,q,fun η i d => charge_bound i measurable_const (fun _ => zero_le_one) u h (j η i d),
    fun ε e a η i d => charge_bound i ((weight_continuous e).comp continuous_norm).measurable
      (fun _ => Compensated.wp _ _) u h (k ε e a η i d)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.FrontPair
