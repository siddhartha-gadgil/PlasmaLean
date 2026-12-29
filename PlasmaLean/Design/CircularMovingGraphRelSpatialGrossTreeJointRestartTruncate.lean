/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartPrimitive

/-! # Identifying each segment contribution inside the accumulated drift -/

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

theorem Dynamics.truncated (d : Dynamics D y i h₀) (l : n < Join.length h₀)
    (g : State → ℝ) (t : ℝ) :
    along g 0 (min t (Join.entry h₀ n).2) (Join.entry h₀ n).1.1 =
      ∫ w in Ioc (knot h₀ n) (min t (knot h₀ (n+1))), g (phase h₀ w) := by
  have k : ((Join.entry h₀ n).1.1 first).1 = knot h₀ n := d.left l
  have m : min t (knot h₀ (n+1)) ≤ 10 :=
    (min_le_right ..).trans ((d.right l).symm.trans_le (d.stamps n l).2.2.1)
  have z : 0 ≤ knot h₀ n := (d.stamps n l).1.1.le.trans_eq (d.left l)
  have e : Ioc (0:ℝ) (min t (knot h₀ (n+1))) ∩ lived (Join.entry h₀ n).1.1 =
      Ioc (knot h₀ n) (min t (knot h₀ (n+1))) := by
    rw [lived,k,(d.visits n l).horizon]
    ext w
    exact ⟨fun b => ⟨b.2.1,b.1.2⟩,fun b =>
      ⟨⟨z.trans_lt b.1,b.2⟩,b.1,b.2.trans m⟩⟩
  rw [along,d.right l,e]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro w h
  exact congrArg g (d.read l ⟨h.1.le,h.2.trans (min_le_right ..)⟩).symm

/-- One forward step in the telescoping sum, also valid for an
observation before the current segment has been born. -/
theorem Dynamics.until_step (d : Dynamics D y i h₀) (l : n < Join.length h₀)
    (b : Frozen (Join.entry h₀ n)) (p : PathIntegrable u₁.2.1 h₀) (z : 0 ≤ t) :
    compensatedAt u₁ (min t (Join.entry h₀ n).2) (Join.entry h₀ n).1.1 -
        u₁.1 (start (Join.entry h₀ n)) =
      untilKnot u₁ h₀ t (n+1) - untilKnot u₁ h₀ t n := by
  rw [compensatedAt,d.truncated l,untilKnot,untilKnot,d.right l]
  rcases le_total t (knot h₀ n) with j|j
  · have e : t ≤ (start (Join.entry h₀ n)).1 := by rw [d.left l]; exact j
    rw [min_eq_left (j.trans (d.inc l).le),min_eq_left j,b t ⟨z,e⟩,
      Ioc_eq_empty_of_le j,setIntegral_empty,sub_zero,sub_self,sub_self]
  have m : knot h₀ n ≤ min t (knot h₀ (n+1)) := le_min j (d.inc l).le
  have i : min t (knot h₀ (n+1)) ≤ finish h₀ := by
    rw [d.end_time]
    exact (min_le_right ..).trans (d.mono l le_rfl)
  rw [min_eq_right j,p.split (d.mono (Nat.zero_le n) l.le) m i,d.at_knot l.le,
    d.read l ⟨m,min_le_right ..⟩,d.linked.1 n l]
  abel
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
