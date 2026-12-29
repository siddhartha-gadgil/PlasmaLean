/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCovAlignment

/-! # Right endpoint approximation of the angular covariance on the occupation measure -/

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

def rightMark (n : ℕ) (z : Marked) := z.1 (following n z.2.1)

theorem rightMark_meas (n : ℕ) : Measurable (rightMark n) := by
  have e : Measurable (fun q : Book × ℕ => q.1 (tick n q.2)) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply (tick n i)
  have m : Measurable (fun q : Marked => q.2.1 * (n+1)) :=
    (measurable_fst.comp measurable_snd).mul measurable_const
  unfold rightMark following
  exact e.comp (measurable_fst.prodMk (Measurable.nat_ceil m))

def rightRate (y : SI.System W) (i : Fin 4) (u : Transition.Jet State) (n : ℕ) (z : Marked) :=
  squareRate y i u (rightMark n z) z.2

theorem rightRate_eq (y : SI.System W) (i : Fin 4) (u : Transition.Jet State)
    (n : ℕ) (z : Marked) :
    rightRate y i u n z = (Transition.Jet.product (frequency y i) u u).2.1 z.2 -
      2 * u.1 (rightMark n z) * u.2.1 z.2 := by
  simp only [rightRate,squareRate,Transition.Jet.product]
  ring

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem rightMark_limit : ∀ᵐ z ∂Q, Tendsto (fun n => rightMark n z) atTop (𝓝 z.2) := by
  filter_upwards [p.time,p.identified,p.lift p.continuous_paths] with z e h k
  have v : z.2.1 ∈ I := ⟨e.1.le,e.2⟩
  have r : Tendsto (fun n => instant (following n z.2.1)) atTop (𝓝 z.2.1) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => following_gap _ v) tendsto_one_div_add_atTop_nhds_zero_nat)
  have l : Tendsto (fun n => instant (following n z.2.1)) atTop (𝓝[I] z.2.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨r,Eventually.of_forall fun n => (following n z.2.1).property⟩
  have c := (k.1 _ v).tendsto.comp l
  change travel z.1 z.2.1 = z.2 at h
  rw [h] at c
  simpa only [Function.comp_def,k.2,rightMark] using c

theorem rightRate_meas (j : u ∈ tests y i) (n : ℕ) :
    Measurable (rightRate y i u n) := by
  have h := p.regularity j
  have k := (p.regularity ((closed y i).mul _ j _ j)).2.1
  simp only [show rightRate y i u n = fun z =>
    (Transition.Jet.product (frequency y i) u u).2.1 z.2 -
      2 * u.1 (rightMark n z) * u.2.1 z.2 from funext (rightRate_eq _ _ _ _)]
  exact (k.comp measurable_snd).sub ((measurable_const.mul
    (h.1.measurable.comp (rightMark_meas n))).mul (h.2.1.comp measurable_snd))

theorem rightRate_major (j : u ∈ tests y i) :
    ∃ f : Marked → ℝ, Integrable f Q ∧
      ∀ᵐ z ∂Q, ∀ n, ‖rightRate y i u n z‖ ≤ f z := by
  obtain ⟨C,h⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  have k := p.drift_int ((closed y i).mul _ j _ j)
  refine ⟨_,k.norm.add ((p.drift_int j).norm.const_mul (2*C)),?_⟩
  filter_upwards [p.marked_support] with z r
  intro n
  rw [rightRate_eq]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h _ (r.1 _ (mem_univ _))) (by norm_num)) (norm_nonneg _)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
