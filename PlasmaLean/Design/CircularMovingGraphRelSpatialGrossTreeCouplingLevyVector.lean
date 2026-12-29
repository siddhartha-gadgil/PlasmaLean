/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyNormal

/-! # Lévy characterization in Euclidean three-space relative to the given past -/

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
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def increment (B : Fin 3 → I → Ω → ℝ) (v w : I) (z : Ω) : Space :=
  WithLp.toLp 2 (fun j => B j w z - B j v z)

variable {B : Fin 3 → I → Ω → ℝ}

theorem Standard.measurable_increment (d : Standard μ ℱ B) (v w : I) :
    Measurable (increment B v w) := by
  have a (j : Fin 3) (t : I) : Measurable (B j t) :=
    (((d j j).left.adapted.stronglyAdapted t).mono (ℱ.le t)).measurable
  exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (Measurable.of_eval fun j => (a j w).sub (a j v))

theorem increment_inner (B : Fin 3 → I → Ω → ℝ) (v w : I) (q : Space) (z : Ω) :
    ⟪increment B v w z,q⟫ = project B q w z - project B q v z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,increment,project,Finset.sum_apply,mul_sub,Finset.sum_sub_distrib]

theorem Standard.transform (d : Standard μ ℱ B) (v w : I) (q : Space) (E : Set Ω) :
    charFun ((μ.restrict E).map (increment B v w)) q =
      ∫ z in E, osc (project B q w z - project B q v z) ∂μ := by
  have r : Continuous (fun x : Space => Complex.exp ((⟪x,q⟫:ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply,integral_map (d.measurable_increment v w).aemeasurable
    r.aestronglyMeasurable]
  simp only [increment_inner,osc]

/-- Lévy characterization on the pulse. The measure need not have total
mass one. Restriction to any past event preserves the Gaussian law of
the complete increment, up to the mass of that event. -/
theorem Standard.brownian [IsFiniteMeasure μ] (d : Standard μ ℱ B) (e : v ≤ w)
    (m : MeasurableSet[ℱ v] E) :
    (μ.restrict E).map (increment B v w) = μ E • normal e := by
  have := (normal e).smul_finite (measure_ne_top μ E)
  apply Measure.ext_of_charFun
  funext q
  rw [d.transform,normal_event]
  exact (d.projection q).characteristic (sq_nonneg _) e m

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
