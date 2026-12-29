/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPaste

/-! # Transferring local integral identities through the finite concatenation -/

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

open Timeline (Balance splitAt)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A₁ A₂ B₁ B₂ : ℝ → V}

theorem balance_adjacent (l : s ≤ t) (h : t ≤ v)
    (p : Balance A₁ B₁ s t) (q : Balance A₁ B₁ t v) :
    Balance A₁ B₁ s v := by
  have e (g : ℝ → V) : splitAt t g g = g := by funext u; simp [splitAt]
  simpa only [e] using p.transit q l h rfl

theorem balance_copy (p : Balance A₁ B₁ s t)
    (b : EqOn A₂ A₁ (Icc s t)) (k : EqOn B₂ B₁ (Icc s t)) :
    Balance A₂ B₂ s t := by
  refine ⟨p.integrable.congr_fun (k.symm.mono Ioc_subset_Icc_self) measurableSet_Ioc,?_⟩
  intro x y i j l
  rw [b (show y ∈ Icc s t from ⟨i.trans j,l⟩),b (show x ∈ Icc s t from ⟨i,j.trans l⟩),
    p.increment _ _ i j l]
  exact setIntegral_congr_fun measurableSet_Ioc
    (k.symm.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc i l)))

theorem Dynamics.balance (d : Dynamics D y i h₀)
    (g : State → V) (f : ℝ → State → V)
    (k : ∀ n < Join.length h₀,
      let z := (Join.entry h₀ n).1.1
      Balance (fun t => g (travel z t)) (fun t => f t (travel z t))
        (knot h₀ n) (knot h₀ (n+1))) :
    Balance (fun t => g (phase h₀ t)) (fun t => f t (phase h₀ t))
      (birth h₀) (finish h₀) := by
  refine d.paste (fun s v => Balance (fun t => g (phase h₀ t))
    (fun t => f t (phase h₀ t)) s v) ?_ (fun _ _ _ => balance_adjacent)
  intro n l
  exact balance_copy (k n l) (fun _ h => congrArg g (d.read l h))
    (fun t h => congrArg (f t) (d.read l h))

theorem Dynamics.in_lifetime (d : Dynamics D y i h₀) (k : n < Join.length h₀) :
    ((Join.entry h₀ n).1.1 first).1 ≤ knot h₀ n ∧
      knot h₀ (n+1) ≤ ((Join.entry h₀ n).1.1 last).1 := by
  exact ⟨(d.left k).le,(d.right k).symm.trans_le
    ((d.stamps n k).2.2.1.trans_eq (d.visits n k).horizon.symm)⟩
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
