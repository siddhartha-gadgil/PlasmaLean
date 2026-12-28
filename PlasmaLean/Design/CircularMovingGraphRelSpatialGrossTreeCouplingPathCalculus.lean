/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathPhysical

/-! # Classical spatial velocity and absolutely continuous energy up to the endpoints -/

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

/-- A vector primitive has the correct relative derivative at both
endpoints even when the vector is frozen outside the interval. -/
theorem velocity_derivative {f g : ℝ → Space} (h : r ≤ s)
    (c : ContinuousOn g (Icc r s))
    (e : ∀ t ∈ Icc r s, f t - f r = ∫ x in Ioc r t, g x)
    (v : t ∈ Icc r s) :
    HasDerivWithinAt f (g t) (Icc r s) t := by
  let k := fun x => max r (min x s)
  have m (x : ℝ) : k x ∈ Icc r s :=
    ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩
  have d : Continuous (g ∘ k) :=
    c.comp_continuous (show Continuous k by unfold k; fun_prop) m
  have l (x : ℝ) (j : x ∈ Icc r s) : (g ∘ k) x = g x := by
    simp only [Function.comp_apply,k,min_eq_left j.2,max_eq_right j.1]
  have a (x : ℝ) (j : x ∈ Icc r s) :
      f x = (∫ y in r..x, (g ∘ k) y) + f r := by
    rw [intervalIntegral.integral_of_le j.1,← sub_eq_iff_eq_add,e _ j]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ q =>
      (l _ ⟨q.1.le,q.2.trans j.2⟩).symm
  have b := intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable r t)
    (d.stronglyMeasurableAtFilter _ _) d.continuousAt
  rw [l _ v] at b
  exact (b.add_const (f r)).hasDerivWithinAt.congr a (a _ v)

/-- An integrable signed rate yields absolute continuity and the
ordinary almost-everywhere derivative on the whole lifetime. -/
theorem work_derivative {f g : ℝ → ℝ} (h : r ≤ s)
    (i : IntegrableOn g (Ioc r s))
    (e : ∀ t ∈ Icc r s, f t - f r = ∫ x in Ioc r t, g x) :
    AbsolutelyContinuousOnInterval f r s ∧
      ∀ᵐ t ∂volume.restrict (Ioc r s), HasDerivAt f (g t) t := by
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr i
  have a (x : ℝ) (j : x ∈ Icc r s) : f x = f r + ∫ y in r..x, g y := by
    rw [intervalIntegral.integral_of_le j.1,add_comm,← sub_eq_iff_eq_add,e _ j]
  constructor
  · have b := (show ContDiffOn ℝ 1 (fun _ => f r) [[r,s]] from
      contDiffOn_const).absolutelyContinuousOnInterval
    apply (b.add (k.absolutelyContinuousOnInterval_intervalIntegral (c:=r) (by simp))).congr
    rw [uIcc_of_le h]
    exact fun x j => (a x j).symm
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [k.ae_hasDerivAt_integral,volume.ae_ne s] with x d v j
  have b := (d (uIcc_of_le h ▸ Ioc_subset_Icc_self j) r (by simp)).const_add (f r)
  apply b.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds j.1 (lt_of_le_of_ne j.2 v)] with y w
  exact a y w

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
