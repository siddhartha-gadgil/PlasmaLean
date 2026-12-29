/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingSdeRecord

/-! # Bounded predictable multipliers and conditional moment equalities -/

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
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

/-- A bounded multiplier known at the beginning of a deterministic interval. -/
structure PastWeight (P : Measure Book) (v : I) (f : Book → ℝ) : Prop where
  adapted : StronglyMeasurable[available v] f
  bound : ∃ C : ℝ, ∀ᵐ z ∂P, ‖f z‖ ≤ C

namespace PastWeight

theorem meas (a : PastWeight P v f) : Measurable f :=
  (a.adapted.mono (available.le v)).measurable

theorem neg (a : PastWeight P v f) : PastWeight P v (-f) := by
  obtain ⟨C,b⟩ := a.bound
  exact ⟨a.adapted.neg,C,by simpa using b⟩

theorem one (P : Measure Book) (v : I) : PastWeight P v 1 :=
  ⟨stronglyMeasurable_const,1,Eventually.of_forall fun _ => by simp⟩

theorem mul (a : PastWeight P v f) (b : PastWeight P v h) : PastWeight P v (f*h) := by
  obtain ⟨C,m⟩ := a.bound
  obtain ⟨E,l⟩ := b.bound
  refine ⟨a.adapted.mul b.adapted,C*E,?_⟩
  filter_upwards [m,l] with z d e
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul d e (norm_nonneg _) ((norm_nonneg _).trans d)

theorem two [IsFiniteMeasure P] (a : PastWeight P v f) (k : MemLp X 2 P) :
    MemLp (f * X) 2 P := by
  obtain ⟨C,b⟩ := a.bound
  have d : MemLp f ∞ P := MemLp.of_bound a.meas.aestronglyMeasurable C b
  exact d.fun_mul k

theorem integrable (a : PastWeight P v f) (k : Integrable X P) : Integrable (f * X) P := by
  obtain ⟨_,b⟩ := a.bound
  exact k.bdd_mul a.meas.aestronglyMeasurable b

theorem transport [IsFiniteMeasure P] (a : PastWeight P v f)
    (m : Integrable X P) (k : Integrable Y P)
    (d : ∀ V, MeasurableSet[available v] V → ∫ z in V, X z ∂P = ∫ z in V, Y z ∂P) :
    ∫ z, f z * X z ∂P = ∫ z, f z * Y z ∂P := by
  have e := available.le v
  have b : P[X|available v] =ᵐ[P] P[Y|available v] :=
    ae_eq_condExp_of_forall_setIntegral_eq e k
      (fun _ _ _ => integrable_condExp.integrableOn)
      (fun _ s _ => (setIntegral_condExp e m s).trans (d _ s))
      stronglyMeasurable_condExp.aestronglyMeasurable
  have z (X : Book → ℝ) (q : Integrable X P) :=
    condExp_mul_of_stronglyMeasurable_left a.adapted (a.integrable q) q
  change (∫ z, (f * X) z ∂P) = ∫ z, (f * Y) z ∂P
  rw [← integral_condExp (f:=f * X) e,← integral_condExp (f:=f * Y) e]
  exact integral_congr_ae ((z _ m).trans ((EventuallyEq.rfl.mul b).trans (z _ k).symm))

end PastWeight

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
