/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartVisible

/-! # Summing rates along the visits of the actual completed path -/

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

def partRisk (a : State → ℝ) (s v : ℝ) (n : ℕ) : Run → ℝ≥0∞ :=
  (Join.available State Arc n).indicator (fun h => risk a s v (Join.entry h n))

def pathRisk (a : State → ℝ) (s v : ℝ) (h : Run) := ∑' n, partRisk a s v n h

theorem partRisk_meas (m : Measurable a) (s v : ℝ) (n : ℕ) :
    Measurable (partRisk a s v n) :=
  ((risk_meas m s v).comp (Join.entry_meas n)).indicator (Join.available_meas n)

theorem risk_zero {x : Arc} (a : State → ℝ) (v : ℝ) (h : x.2 < s) :
    risk a s v x = 0 := by
  have q : ∀ u ∈ Ico s v, atRisk a x u = 0 := by
    intro u j
    have k : x ∉ running u := fun b => h.not_ge (j.1.trans b.2)
    simp [atRisk,k]
  exact (setLIntegral_congr_fun measurableSet_Ico (g:=fun _ => 0) q).trans lintegral_zero

theorem risk_at_reading (m : Measurable a) (v : ℝ)
    (o : MeasurableSet E) (l : MeasurableSet T) (e : reads r s T E)
    (q : ∀ᵐ h ∂Q, Coherent h) (n : ℕ) :
    (∫⁻ z in E, risk a s v z.2 ∂reading r n Q) =
      ∫⁻ h in T, partRisk a s v n h ∂Q := by
  have j : Measurable (fun x : Visit => risk a s v x.2) :=
    (risk_meas m s v).comp measurable_snd
  rw [← lintegral_indicator o,reading,lintegral_map (j.indicator o) (visit_meas r n),
    partRisk,lintegral_indicator (Join.available_meas n),
    Measure.restrict_restrict (Join.available_meas n),inter_comm,
    ← Measure.restrict_restrict l,← lintegral_indicator l]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae q,ae_restrict_mem (Join.available_meas n)] with h c b
  by_cases i : s ≤ (Join.entry h n).2
  · by_cases k : h ∈ T
    · rw [indicator_of_mem ((e h c n b i).mp k),indicator_of_mem k]
      rfl
    rw [indicator_of_notMem (mt (e h c n b i).mpr k),indicator_of_notMem k]
  have z := risk_zero a v (lt_of_not_ge i)
  have z' : risk a s v (atVisit r n h).2 = 0 := z
  by_cases k : h ∈ T <;> by_cases f : atVisit r n h ∈ E <;> simp [f,k,z,z']

theorem risk_on_readings (m : Measurable a) (v : ℝ)
    (o : MeasurableSet E) (l : MeasurableSet T) (e : reads r s T E)
    (q : ∀ᵐ h ∂Q, Coherent h) :
    (∫⁻ z in E, risk a s v z.2 ∂readings r Q) =
      ∫⁻ h in T, pathRisk a s v h ∂Q := by
  rw [← lintegral_indicator o,readings,lintegral_sum_measure,
    show (pathRisk a s v) = (fun h => ∑' n, partRisk a s v n h) from rfl,
    lintegral_tsum (fun i => (partRisk_meas m s v i).aemeasurable)]
  apply tsum_congr
  intro n
  rw [lintegral_indicator o]
  exact risk_at_reading m v o l e q n
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
