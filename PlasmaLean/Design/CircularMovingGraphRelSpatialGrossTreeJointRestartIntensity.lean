/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPhase

/-! # The sum of excursion exposures equals the physical occupation integral -/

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

def sliceRate (a : State → ℝ) (h : Run) (n : ℕ) (t : ℝ) :=
  if n < Join.length h then atRisk a (Join.entry h n) t else 0

theorem slice_meas (m : Measurable a) (h : Run) (n : ℕ) :
    Measurable (sliceRate a h n) :=
  Measurable.ite (.const _) ((atRisk_meas m).comp measurable_prodMk_left) measurable_const

theorem partRisk_eq (a : State → ℝ) (s v : ℝ) (h : Run) (n : ℕ) :
    partRisk a s v n h = ∫⁻ u in Ico s v, sliceRate a h n u ∂labTime := by
  by_cases l : n < Join.length h <;> simp [partRisk,Join.available,sliceRate,l,risk]

theorem Coherent.slice_zero (c : Coherent h₀) (a : State → ℝ)
    (l : ¬ Live h₀ t n) (e : t ≠ (Join.entry h₀ n).2) :
    sliceRate a h₀ n t = 0 := by
  by_cases k : n < Join.length h₀
  · have j : Join.entry h₀ n ∉ running t := by
      intro j
      apply l
      refine ⟨k,?_⟩
      rw [← c.left k,← c.right k]
      exact ⟨j.1,lt_of_le_of_ne j.2 e⟩
    simp [sliceRate,k,atRisk,j]
  simp [sliceRate,k]

theorem Coherent.sum_rate (c : Coherent h₀) (a : State → ℝ)
    (e : ∀ n, t ≠ (Join.entry h₀ n).2) :
    (∑' n, sliceRate a h₀ n t) = intensity a h₀ t := by
  by_cases k : t ∈ Ico (birth h₀) (finish h₀)
  · obtain ⟨n,l⟩ := c.locate k
    have z : ∀ i, i ≠ n → sliceRate a h₀ i t = 0 :=
      fun i j => c.slice_zero a (fun v => j (c.unique v l)) (e i)
    rw [tsum_eq_single n z,sliceRate,ite_eq_left l.1,c.intensity_live l]
  rw [intensity,indicator_of_notMem k]
  exact tsum_eq_zero_iff.mpr fun n => c.slice_zero a (fun l => k (c.when_live l)) (e n)

theorem Coherent.pathRisk_eq (c : Coherent h₀) (m : Measurable a) (s v : ℝ) :
    pathRisk a s v h₀ = ∫⁻ t in Ico s v, intensity a h₀ t ∂labTime := by
  simp_rw [pathRisk,partRisk_eq]
  rw [← lintegral_tsum (fun i => (slice_meas m h₀ i).aemeasurable)]
  have j : ∀ᵐ t ∂labTime, ∀ n, t ≠ (Join.entry h₀ n).2 :=
    ae_all_iff.mpr fun n => ae_restrict_of_ae (volume.ae_ne _)
  exact lintegral_congr_ae ((ae_restrict_of_ae j).mono fun _ h => c.sum_rate a h)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
