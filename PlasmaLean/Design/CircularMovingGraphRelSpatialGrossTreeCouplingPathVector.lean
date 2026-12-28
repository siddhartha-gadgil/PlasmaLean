/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathRecord
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Vector primitive and absolute continuity with integrable acceleration -/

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

/-- A vector quantity on a closed lifetime with integrable derivative. -/
structure Primitive (f g : ℝ → Space) (r s : ℝ) : Prop where
  integral : IntegrableOn g (Ioc r s)
  change : ∀ a b, r ≤ a → a ≤ b → b ≤ s → f b - f a = ∫ t in Ioc a b, g t
  absolute : AbsolutelyContinuousOnInterval f r s
  derivative : ∀ᵐ t ∂volume.restrict (Ioc r s), HasDerivAt f (g t) t

/-- Coordinate identities give the full vector equation. The absolute
continuity assertion uses the vector-valued primitive theorem. -/
theorem vector_primitive {f g : ℝ → Space} (h : r ≤ s)
    (e : ∀ j : Fin 3, IntegrableOn (fun t => g t j) (Ioc r s) ∧
      ∀ a b, r ≤ a → a ≤ b → b ≤ s → f b j - f a j = ∫ t in Ioc a b, g t j) :
    Primitive f g r s := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have i : IntegrableOn g (Ioc r s) :=
    L.integrable_comp_iff.mp (MeasureTheory.Integrable.of_eval fun j => (e j).1)
  have d (a b : ℝ) (w : r ≤ a) (v : a ≤ b) (l : b ≤ s) :
      f b - f a = ∫ t in Ioc a b, g t := by
    have q := i.mono_set (Ioc_subset_Ioc w l)
    ext j
    let p : Space →L[ℝ] ℝ := EuclideanSpace.proj j
    change p (f b - f a) = p (∫ t in Ioc a b, g t)
    rw [map_sub,← p.integral_comp_comm q]
    exact (e j).2 a b w v l
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr i
  have a (x : ℝ) (j : x ∈ Icc r s) : f x = f r + ∫ y in r..x, g y := by
    rw [intervalIntegral.integral_of_le j.1,add_comm,← sub_eq_iff_eq_add,d _ _ le_rfl j.1 j.2]
  refine ⟨i,d,?_,?_⟩
  · have b := (show ContDiffOn ℝ 1 (fun _ => f r) [[r,s]] from
      contDiffOn_const).absolutelyContinuousOnInterval
    apply (b.add (k.absolutelyContinuousOnInterval_intervalIntegral' (c:=r) (by simp))).congr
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
