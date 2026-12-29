/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductFull

/-! # Recovering momentum as a stochastic integral against the full driver -/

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
variable {κ : ℝ} {q : Space} {j k l : Fin 3} {x : State}

open Stochastic
variable {p : Ledger D y i univ P Q}
    {T : Fin 3 → I → Book → ℝ} {U : Fin 3 → I → Enlarged → ℝ}

def enlargedClip (κ : ℝ) (j : Fin 3) (n : ℕ) (l : Fin 3) :=
  enlargedRate (boundedRow κ j n l)

theorem enlargedClip_fixed (P : Measure Book) (κ : ℝ) (j : Fin 3) (n : ℕ) :
    FixedRow (labClock (enlargedLaw P)) isotropic (enlargedClip κ j n) :=
  fun _ => Eventually.of_forall fun _ => by simp [isotropic]

theorem TangentialDriver.enlarged_clip (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (j : Fin 3) (n : ℕ) :
    ∃ Y, Row (labClock (enlargedLaw P)) enlargedPast (filled T U) (enlargedClip κ j n) Y := by
  have := p.finite
  exact row_exists (fun l => d.complete e l l)
    (fun l => (p.live_clipped κ n j l).left triplePast)

theorem TangentialDriver.enlarged_coefficient (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (j l : Fin 3) :
    MemLp (extendedSigma y i j l) 2 (labClock (enlargedLaw P)).law := by
  have a := d.filled_matrix e j
  have b := (a.mixed l).integrable
  apply (memLp_two_iff_integrable_sq b.aestronglyMeasurable).mpr
  apply a.variance.integrable.mono' (b.aemeasurable.pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f:=fun k => extendedSigma y i j k z ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ l)

theorem TangentialDriver.full_recovery (d : TangentialDriver p κ T)
    (e : ∀ j, Fills P κ j (U j)) (j : Fin 3) :
    SquareRow (labClock (enlargedLaw P)) enlargedPast (filled T U)
      (extendedSigma y i j) (original (noise y i j)) := by
  have := p.finite
  apply (d.filled_matrix e j).recover (d.enlarged_clip e j)
    (enlargedClip_fixed P κ j) (d.enlarged_coefficient e j)
  · intro n l z
    by_cases h : (z.1.1,z.2) ∈ liveSet
    · simp only [enlargedClip,extendedSigma,enlargedRate,activeRate,
        Set.indicator_of_mem h,Function.comp_apply]
      exact clipped_error d.rate n j l _
    simp [enlargedClip,extendedSigma,enlargedRate,activeRate,h]
  intro l z
  by_cases h : (z.1.1,z.2) ∈ liveSet
  · simp only [enlargedClip,extendedSigma,enlargedRate,activeRate,
      Set.indicator_of_mem h,Function.comp_apply]
    exact clipped_eventually d.rate j l _
  simp [enlargedClip,extendedSigma,enlargedRate,activeRate,h]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
