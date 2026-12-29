/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyAdapted

/-! # Conditioning on incident histories in the dilated physical filtration -/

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


open Dilated

def advance (p : 0 < κ) (j : I) : Duration κ :=
  ⟨κ*j.val,mul_nonneg p.le j.property.1,mul_le_mul_of_nonneg_left j.property.2 p.le⟩

theorem advance_mono (p : 0 < κ) : Monotone (advance p) :=
  fun _ _ e => mul_le_mul_of_nonneg_left e p.le

theorem instant_advance (p : 0 < κ) (j : I) :
    instantAt p (advance p j) = j :=
  Subtype.ext (mul_div_cancel_left₀ _ p.ne')

theorem advance_instant (p : 0 < κ) (j : Duration κ) :
    advance p (instantAt p j) = j :=
  Subtype.ext (mul_div_cancel₀ _ p.ne')

def history (Y : Type) [m : MeasurableSpace Y] (p : 0 < κ) :=
  (past Y).comp (instant_mono p)

theorem marked_physical (p : 0 < κ) [IsFiniteMeasure μ₀] {N : Duration κ → Book → ℝ}
    (m : Martingale N (Dilated.view p) μ₀) :
    Martingale (fun t x => N t x.1) (history Y p) (attach μ₀ G₀) := by
  have h : (Dilated.view p).comp (advance_mono p) = available := by
    apply Filtration.ext
    funext t
    simp only [Filtration.comp_apply]
    change available (instantAt p (advance p t)) = _
    rw [instant_advance]
  have b := m.comp (advance_mono p)
  rw [h] at b
  have l := (marked (G₀:=G₀) b).comp (instant_mono p)
  have k : (fun t => liftLeft Y (fun n => N (advance p n)) (instantAt p t)) =
      (fun t (x : Book × Y) => N t x.1) := by
    funext t x
    simp only [liftLeft,advance_instant]
  rw [k] at l
  exact l

theorem attach_scaled (κ : ℝ) [IsFiniteMeasure μ₀] :
    attach (Dilated.population κ μ₀) G₀ = (κ^2).toNNReal • attach μ₀ G₀ := by
  ext V m
  rw [attach,Dilated.population,← Measure.coe_nnreal_smul,Measure.compProd_apply m,
    lintegral_smul_measure,attach,smul_apply,Measure.compProd_apply m]
  rfl

theorem preserve_physical (p : 0 < κ) [IsFiniteMeasure μ₀]
    {N : Duration κ → Book → ℝ} (m : Martingale N (Dilated.view p) (Dilated.population κ μ₀)) :
    Martingale (fun t x => N t x.1) (history Y p)
      ((κ^2).toNNReal • attach μ₀ G₀) := by
  have : IsFiniteMeasure (Dilated.population κ μ₀) := by unfold Dilated.population; infer_instance
  rw [← attach_scaled]
  exact marked_physical p m

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
