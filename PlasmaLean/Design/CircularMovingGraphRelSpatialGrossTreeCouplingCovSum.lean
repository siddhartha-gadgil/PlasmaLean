/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovAnchor

/-! # Telescoping conditional variances without a moment assumption on the force -/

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
variable {u' : Transition.Jet State} {V : Set Book}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem rightRate_int (j : u ∈ tests y i) (n : ℕ) :
    Integrable (rightRate y i u n) Q := by
  obtain ⟨_,h,k⟩ := p.rightRate_major j
  exact h.mono' (p.rightRate_meas j n).aestronglyMeasurable (k.mono fun _ e => e n)

theorem rightRate_limit (j : u ∈ tests y i) (U : Set Marked) :
    Tendsto (fun n => ∫ z in U, rightRate y i u n z ∂Q) atTop
      (𝓝 (∫ z in U, rateCov y i u u z.2 ∂Q)) := by
  obtain ⟨f,h,k⟩ := p.rightRate_major j
  refine tendsto_integral_of_dominated_convergence f
    (fun _ => (p.rightRate_meas j _).aestronglyMeasurable) h.integrableOn
    (fun n => ae_restrict_of_ae (k.mono fun _ e => e n)) ?_
  filter_upwards [ae_restrict_of_ae p.rightMark_limit] with z l
  have c : Continuous (fun x => squareRate y i u x z.2) := by
    have := (p.regularity j).1
    unfold squareRate
    fun_prop
  simpa only [rightRate,squareRate,Function.comp_def,sub_self,mul_zero,zero_mul,
    zero_add,rateCov] using (c.tendsto _).comp l

theorem sum_lower (j : u ∈ tests y i) {k l : ℕ} (v : k ≤ l) (t : l ≤ 10*(n+1))
    (m : MeasurableSet[observed (tick n k)] V) :
    (∫ z in Prod.fst ⁻¹' V ∩ during (instant (tick n k)) (instant (tick n l)),
        rightRate y i u n z ∂Q) ≤
      (∫ z in V, corrected u (tick n l) z ^ 2 ∂P) -
        ∫ z in V, corrected u (tick n k) z ^ 2 ∂P := by
  have d := (p.rightRate_int j n).integrableOn (s:=Prod.fst ⁻¹' V)
  rw [inter_comm,← Measure.restrict_restrict (measurable_during _ _)]
  induction l, v using Nat.le_induction with
  | base => simp [during]
  | succ l v ih =>
    have a := (tick_order (v.trans (Nat.le_of_succ_le t)) (Nat.le_of_succ_le t)).mpr v
    have b := (tick_step (j:=l) t).1
    have f := p.right_bound j b (observed.mono a _ m)
    rw [inter_comm,← Measure.restrict_restrict (measurable_during _ _)] at f
    rw [during_add d (instant_le.mpr a) (instant_le.mpr b)]
    have h : (∫ z in during (instant (tick n l)) (instant (tick n (l+1))),
        rightRate y i u n z ∂Q.restrict (Prod.fst ⁻¹' V)) ≤
        (∫ z in V, corrected u (tick n (l+1)) z ^ 2 ∂P) -
          ∫ z in V, corrected u (tick n l) z ^ 2 ∂P := by
      apply le_trans _ f
      apply le_of_eq
      apply setIntegral_congr_fun (measurable_during _ _)
      intro z q
      rw [rightRate,rightMark,following_eq t q]
    linarith only [ih (Nat.le_of_succ_le t),h]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
