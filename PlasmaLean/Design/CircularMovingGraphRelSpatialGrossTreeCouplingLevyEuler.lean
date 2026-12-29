/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyWeight

/-! # One Euler step for conditional characteristic functions -/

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

variable [IsFiniteMeasure μ] {H : Ω → ℂ}

theorem Law.quadratic_eval (p : Law μ ℱ X c) (e : v ≤ w) (d : Weight ℱ v H) :
    (∫ z, H z * quadratic (X w z - X v z) ∂μ) =
      (((1-c*(w.val-v.val)/2):ℝ):ℂ) * (∫ z, H z ∂μ) := by
  let f (z : Ω) := X w z - X v z
  have i : Integrable f μ := (p.process.adapted.integrable w).sub (p.process.adapted.integrable v)
  have j : Integrable (fun z => f z ^ 2) μ := (p.process.change_two v w).integrable_sq
  have a := d.moment i 0 (fun _ b => by rw [p.first e b,zero_mul])
  have b := d.moment j (c*(w.val-v.val)) (fun _ b => p.second e b)
  have r : (fun z => H z * quadratic (X w z - X v z)) =
      (fun z => H z + (H z * (f z : ℂ)) * Complex.I - (H z * ((f z ^ 2:ℝ):ℂ)) * (1/2)) := by
    funext z
    unfold quadratic f
    push_cast
    ring
  have u : Integrable (fun z => (H z * (f z : ℂ)) * Complex.I) μ := (d.bdd (i.ofReal (𝕜:=ℂ))).mul_const Complex.I
  have l : Integrable (fun z => (H z * ((f z ^ 2:ℝ):ℂ)) * (1/2)) μ :=
    (d.bdd (j.ofReal (𝕜:=ℂ))).mul_const (1/2)
  rw [r,integral_sub ((d.integrable μ).fun_add u) l,integral_add (d.integrable μ) u,
    integral_mul_const,integral_mul_const,a,b]
  push_cast
  ring

theorem Law.one_step (p : Law μ ℱ X c) (e : v ≤ w) (d : Weight ℱ v H) :
    ‖(∫ z, H z * osc (X w z - X v z) ∂μ) -
      (((1-c*(w.val-v.val)/2):ℝ):ℂ) * (∫ z, H z ∂μ)‖ ≤
      ∫ z, ‖err (X w z - X v z)‖ ∂μ := by
  have m (t : I) : Measurable (X t) :=
    ((p.process.adapted.stronglyAdapted t).mono (ℱ.le t)).measurable
  have a : Integrable (fun z => H z * osc (X w z - X v z)) μ := by
    apply d.bdd
    have r : Continuous osc := by unfold osc; fun_prop
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
      ((r.measurable.comp ((m w).sub (m v))).aestronglyMeasurable)
    exact Eventually.of_forall fun z => le_of_eq (osc_norm _)
  have b := d.bdd (p.err_integrable v w)
  have k : (fun z => H z * quadratic (X w z - X v z)) =
      (fun z => H z * osc (X w z - X v z) - H z * err (X w z - X v z)) := by
    funext z
    rw [err,mul_sub,sub_sub_cancel]
  rw [←p.quadratic_eval e d,k,integral_sub a b,sub_sub_cancel]
  refine (norm_integral_le_integral_norm _).trans (integral_mono b.norm
    (p.err_integrable v w).norm ?_)
  intro z
  simp only [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (d.bound z)

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
