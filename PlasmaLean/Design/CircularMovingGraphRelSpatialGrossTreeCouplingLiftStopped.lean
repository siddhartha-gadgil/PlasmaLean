/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftNested

/-! # Elementary multipliers for a general square-integrable martingale -/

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

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
/-- A predictable position on a fixed interval, held constant from
its left endpoint, evaluated at the stopped martingale increments. -/
def gain (X : I → Ω → ℝ) (f : Ω → ℝ) (s t v : I) :=
  f * (X (min v t) - X (min v s))

theorem project_gain_late [IsFiniteMeasure μ] (h : Martingale X ℱ μ)
    (k : ∀ v, MemLp (X v) 2 μ) (d : Multiplier ℱ μ s f)
    (e : s ≤ v) :
    μ[f * (X t - X s)|ℱ v] =ᵐ[μ] gain X f s t v := by
  have a := d.adapted.mono (ℱ.mono e)
  have g := (k t).sub (k s)
  rcases le_total t v with l|l
  · rw [gain,min_eq_right l,min_eq_right e]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le v)
      (a.mul (((h.stronglyAdapted t).mono (ℱ.mono l)).sub
        ((h.stronglyAdapted s).mono (ℱ.mono e))))
      ((d.two g).integrable (by norm_num)))
  have b := condExp_sub (h.integrable t) (h.integrable s) (ℱ v)
  rw [condExp_of_stronglyMeasurable (ℱ.le v)
    ((h.stronglyAdapted s).mono (ℱ.mono e)) (h.integrable s)] at b
  rw [gain,min_eq_left l,min_eq_right e]
  apply (condExp_mul_of_stronglyMeasurable_left a ((d.two g).integrable (by norm_num))
    (g.integrable (by norm_num))).trans
  exact EventuallyEq.rfl.mul (b.trans ((h.condExp_ae_eq l).sub EventuallyEq.rfl))

theorem project_gain [IsFiniteMeasure μ] (h : Martingale X ℱ μ)
    (k : ∀ v, MemLp (X v) 2 μ) (d : Multiplier ℱ μ s f) (q : s ≤ t) (v : I) :
    μ[f * (X t - X s)|ℱ v] =ᵐ[μ] gain X f s t v := by
  rcases le_total s v with l|l
  · exact project_gain_late h k d l
  have a := project_gain_late (t:=t) h k d (le_refl s)
  rw [gain,min_eq_left q,min_self,sub_self,mul_zero] at a
  rw [gain,min_eq_left (l.trans q),min_eq_left l,sub_self,mul_zero]
  apply (condExp_condExp_of_le (ℱ.mono l) (ℱ.le s)).symm.trans
  exact (condExp_congr_ae a).trans (by rw [condExp_zero])

theorem gain_martingale [IsFiniteMeasure μ] (h : Martingale X ℱ μ)
    (k : ∀ v, MemLp (X v) 2 μ) (d : Multiplier ℱ μ s f) (q : s ≤ t) :
    Martingale (gain X f s t) ℱ μ := by
  constructor
  · intro v
    rcases le_total s v with l|l
    · exact (d.adapted.mono (ℱ.mono l)).mul
        (((h.stronglyAdapted _).mono (ℱ.mono (min_le_left v t))).sub
         ((h.stronglyAdapted _).mono (ℱ.mono (min_le_left v s))))
    rw [gain,min_eq_left (l.trans q),min_eq_left l,sub_self,mul_zero]
    exact stronglyMeasurable_const
  intro v w l
  exact (condExp_congr_ae (project_gain h k d q w).symm).trans
    ((condExp_condExp_of_le (ℱ.mono l) (ℱ.le w)).trans
      (project_gain h k d q v))

theorem gain_continuous (a : ∀ᵐ z ∂μ, Continuous (fun v => X v z)) (f : Ω → ℝ)
    (s t : I) : ∀ᵐ z ∂μ, Continuous (fun v => gain X f s t v z) := by
  filter_upwards [a] with z h
  have e (u : I) : Continuous (fun v : I => min v u) := continuous_id.min continuous_const
  exact continuous_const.mul ((h.comp (e t)).sub (h.comp (e s)))


theorem SquareMartingale.gain [IsFiniteMeasure μ] (p : SquareMartingale ℱ μ X)
    (a : s ≤ t) (d : Multiplier ℱ μ s f) :
    SquareMartingale ℱ μ (Stochastic.gain X f s t) := by
  refine ⟨gain_martingale p.adapted p.square d a,
    fun _ => d.two (p.change_two _ _),gain_continuous p.continuous f s t,?_⟩
  have e (v : I) : clockZero ≤ v := v.property.1
  simp only [Stochastic.gain,min_eq_left (e t),min_eq_left (e s),sub_self,mul_zero]
  exact EventuallyEq.rfl

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
