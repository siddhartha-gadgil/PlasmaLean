/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyKernel

/-! # An entire prior mark preserves both phase martingales -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable [IsFiniteMeasure μ₀]

def average (G : Kernel State Y) (f : Book × Y → ℝ) (z : Book) :=
  ∫ y, f (z,y) ∂G (origin z)

theorem averaged (h : Multiplier (past Y) (attach μ₀ G₀) j g₀) :
    Multiplier available μ₀ j (average G₀ g₀) := by
  constructor
  · have e : Measurable[available j] origin := first_known j
    let k := G₀.comap origin e
    have : IsMarkovKernel k := by unfold k; infer_instance
    exact StronglyMeasurable.integral_kernel_prod_right
      (κ:=k) (f:=fun z y => g₀ (z,y)) h.adapted
  obtain ⟨C,c⟩ := h.bound
  unfold attach at c
  refine ⟨C,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd c] with z h
  have a : ∀ᵐ y ∂G₀ (origin z), ‖g₀ (z,y)‖ ≤ C := h
  simpa only [average,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const a

theorem weighted (h : Multiplier (past Y) (attach μ₀ G₀) j g₀)
    {g : Book → ℝ} (a : Integrable g μ₀) :
    (∫ z, g₀ z * g z.1 ∂attach μ₀ G₀) = ∫ x, average G₀ g₀ x * g x ∂μ₀ := by
  have b : Integrable (g ∘ Prod.fst) (attach μ₀ G₀) :=
    (attached.integrable_comp a.aestronglyMeasurable).mpr a
  rw [attach,Measure.integral_compProd (f:=fun z => g₀ z * g z.1) (h.integrable b)]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_mul_const (g x) (fun y => g₀ (x,y))

theorem marked_mean (m : Martingale M₀ available μ₀) (e : j ≤ k)
    (h : Multiplier (past Y) (attach μ₀ G₀) j g₀) :
    (∫ z, g₀ z * M₀ k z.1 ∂attach μ₀ G₀) = ∫ z, g₀ z * M₀ j z.1 ∂attach μ₀ G₀ := by
  rw [weighted h (m.integrable k),weighted h (m.integrable j)]
  have a := averaged h
  have v := m.integrable k
  have b := condExp_mul_of_stronglyMeasurable_left a.adapted (a.integrable v) v
  change (∫ x, (average G₀ g₀ * M₀ k) x ∂μ₀) = ∫ x, (average G₀ g₀ * M₀ j) x ∂μ₀
  rw [← integral_condExp (f:=average G₀ g₀ * M₀ k) (available.le j)]
  exact integral_congr_ae (b.trans (EventuallyEq.rfl.mul (m.condExp_ae_eq e)))

theorem marked (m : Martingale M₀ available μ₀) :
    Martingale (liftLeft Y M₀) (past Y) (attach μ₀ G₀) := by
  have := finite μ₀ G₀
  have a : StronglyAdapted (past Y) (liftLeft Y M₀) :=
    fun u => (m.stronglyAdapted u).comp_measurable (left Y u)
  have b (u : I) : Integrable (liftLeft Y M₀ u) (attach μ₀ G₀) :=
    (attached.integrable_comp (m.integrable u).aestronglyMeasurable).mpr (m.integrable u)
  refine ⟨a,?_⟩
  intro j k e
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((past Y).le j) (b k)
    (fun _ _ _ => (b j).integrableOn) ?_ (a j).aestronglyMeasurable
  intro V n _
  have h : Multiplier (past Y) (attach μ₀ G₀) j (V.indicator fun _ => 1) := by
    refine ⟨stronglyMeasurable_const.indicator n,1,Eventually.of_forall fun z => ?_⟩
    by_cases r : z ∈ V <;> simp [r]
  have l (u : I) : (∫ z, V.indicator (fun _ => (1:ℝ)) z * M₀ u z.1 ∂attach μ₀ G₀) =
      ∫ z in V, liftLeft Y M₀ u z ∂attach μ₀ G₀ := by
    rw [← integral_indicator ((past Y).le j V n)]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases r : z ∈ V <;> simp [r,liftLeft]
  exact (l j).symm.trans ((marked_mean m e h).symm.trans (l k))

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
