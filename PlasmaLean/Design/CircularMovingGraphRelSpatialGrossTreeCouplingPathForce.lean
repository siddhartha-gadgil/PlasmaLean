/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathWeights

/-! # A marked estimate for signed drift with full-history weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- Fubini with a bounded weight allowed to depend on the entire history.
No predictability assumption on this weight is needed. -/
theorem weighted_occupation (m : Measurable g) (k : Integrable g (occupied D y i 0 10))
    {w : Book → ℝ} {C : ℝ} (l : Measurable w) (v : ∀ z, ‖w z‖ ≤ C) (r s : ℝ) :
    (∫ z in during r s, w z.1 * g z.2 ∂Q) = ∫ z, w z * along g r s z ∂P := by
  have := p.finite
  obtain ⟨J,h,_,d⟩ := p.disintegrate
  rw [← p.joint,← d] at k
  have e : Integrable (fun x : Marked => w x.1 * g x.2) (P ⊗ₘ J) :=
    (k.comp_measurable measurable_snd).bdd_mul
      (l.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun _ => v _)
  have t : during r s = univ ×ˢ slot r s := by
    ext z
    exact ⟨fun h => ⟨mem_univ _,h⟩,fun h => h.2⟩
  rw [t,← d,Measure.setIntegral_compProd MeasurableSet.univ (slot_meas _ _) e.integrableOn,
    setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [p.along_eq d r s m] with z q
  rw [← q]
  exact integral_const_mul _ _

/-- A single-step cost controls the increase of the bounded penalty.
The error of linearizing the compensator uses only the first moment
of the drift. -/
theorem penalty_cost (j : u ∈ tests y i) (h : a ≤ b) :
    (∫ z, penalty (change u b z) ∂P) - (∫ z, penalty (change u a z) ∂P) ≤
      ∫ z in during (instant a) (instant b),
        (squareRate y i u (z.1 a) z.2 + remainder u a b z.1 * ‖u.2.1 z.2‖) ∂Q := by
  have g := (p.regularity j).2
  have m := p.remainder_meas j a b
  have e := remainder_bound u a b
  have t := (p.square j).rate_int a
  have v : Integrable (fun z : Marked => remainder u a b z.1 * ‖u.2.1 z.2‖) Q :=
    (p.drift_int j).norm.bdd_mul (m.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun _ => e _)
  have l := p.linear_cancel j h
  rw [integral_add t.integrableOn v.integrableOn,
    ← (p.square j).direct h (fun _ => by simp),
    p.weighted_occupation g.1.norm g.2.norm m e,
    ← zero_add (∫ z, (u.1 (z b) - u.1 (z a))^2 ∂P),← l.2,
    ← integral_add' l.1 ((p.square j).value_int a b),
    ← integral_add' (l.1.add ((p.square j).value_int a b))
      ((p.along_int g.1.norm g.2.norm (instant a) (instant b)).bdd_mul m.aestronglyMeasurable (ae_of_all _ e)),
    ← integral_sub (p.penalty_int j b) (p.penalty_int j a)]
  apply integral_mono_ae ((p.penalty_int j b).sub (p.penalty_int j a))
    ((l.1.add ((p.square j).value_int a b)).add
      ((p.along_int g.1.norm g.2.norm (instant a) (instant b)).bdd_mul m.aestronglyMeasurable (ae_of_all _ e)))
  filter_upwards [p.accrual_add j h] with z k
  have q : change u b z = change u a z + (u.1 (z b) - u.1 (z a)) -
      along u.2.1 (instant a) (instant b) z := by
    unfold change corrected
    rw [k]
    ring
  apply (penalty_step q).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (norm_nonneg _))

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
