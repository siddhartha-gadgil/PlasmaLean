/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDrift

/-! # Perturbative averaged temperatures, including drift subtraction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract Cuts Rel.Transfer
variable {a : Rel.Kernel.Preparation} {c n t : ℝ} {x : Rel.Kernel.Zone a c n}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W : Set Space} {σ : SI.System W} {z : Space}

variable {D : Set Space} {C : ℝ} {g : Space → ℝ}

/-- A common budget for each of the three profile deviations. -/
structure Mean (D : Set Space) (g : Space → ℝ) (C : ℝ) : Prop where
  finite : volume D ≠ ⊤
  pos : 0 < volume.real D
  int : IntegrableOn g D
  small : C*(∫ z in D, g z) ≤ 0.001 * volume.real D

theorem Mean.error {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : Space → X} {a : X} (m : Mean D g C) (i : IntegrableOn f D)
    (b : ∀ᵐ z ∂volume.restrict D, ‖f z - a‖ ≤ C*g z) :
    ‖avg D f - a‖ ≤ 0.001 := by
  have j : IntegrableOn (fun _ => a) D := integrableOn_const m.finite
  have z : avg D f - a = (volume.real D)⁻¹ • ∫ x in D, f x - a := by
    rw [integral_sub i j,setIntegral_const,smul_sub,inv_smul_smul₀ m.pos.ne',avg]
  rw [z,norm_smul,Real.norm_of_nonneg (inv_pos.mpr m.pos).le,inv_mul_eq_div,div_le_iff₀ m.pos]
  refine (norm_integral_le_of_norm_le (m.int.const_mul C) b).trans ?_
  rw [integral_const_mul]
  exact m.small

variable {N T : ℝ}
private theorem shifted {n e j : ℝ} (pn : 0.3 ≤ N) (pt : T ∈ Icc 0 20)
    (a : |n-N| ≤ 0.001) (b : |e-N*T| ≤ 0.001) (c : |j| ≤ 0.001) :
    T-0.25 ≤ e/n - (j/n)^2 ∧ e/n - (j/n)^2 ≤ T+0.25 := by
  rw [abs_le] at a b
  have p : 0.299 ≤ n := by linarith
  have z : 0 < n := by linarith
  have t : |e/n-T| ≤ 0.1 := by
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ z,div_le_iff₀ z]
    constructor <;> nlinarith [pt.1,pt.2,mul_le_mul_of_nonneg_right a.1 pt.1,
      mul_le_mul_of_nonneg_right a.2 pt.1]
  have q : |j/n| ≤ 0.01 := by
    rw [abs_div,abs_of_pos z,div_le_iff₀ z]
    linarith
  have w := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at w
  rw [abs_le] at t
  constructor <;> linarith [sq_nonneg (j/n)]


theorem Mean.margins {X : ℝ} {m : Cuts.Moment} (h : Mean D g C)
    (b : Cuts.MomentBound m D X) (pn : 0.3 ≤ N) (pt : T ∈ Icc 0 20)
    (e : ∀ᵐ z ∂volume.restrict D, ‖m.n z - N‖ ≤ C*g z ∧ ‖m.j z - 0‖ ≤ C*g z ∧
      ‖m.e z - N*T‖ ≤ C*g z) :
    10^20*N - 5*10^18 ≤ m.density D ∧ T-0.25 ≤ m.temperature D ∧
      m.temperature D ≤ T+0.25 := by
  have f := h.finite.lt_top
  have s := h.error (IntegrableOn.of_bound f b.n.aestronglyMeasurable X
    (b.bounded.mono fun _ p => p.1)) (e.mono fun _ p => p.1)
  have j := h.error (IntegrableOn.of_bound f b.j.aestronglyMeasurable X
    (b.bounded.mono fun _ p => p.2.1)) (e.mono fun _ p => p.2.1)
  have k := h.error (IntegrableOn.of_bound f b.e.aestronglyMeasurable X
    (b.bounded.mono fun _ p => p.2.2)) (e.mono fun _ p => p.2.2)
  rw [sub_zero] at j
  rw [Real.norm_eq_abs] at s k
  refine ⟨?_,shifted pn pt s k (by rwa [abs_norm])⟩
  unfold Cuts.Moment.density
  linarith [(abs_le.mp s).1]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
