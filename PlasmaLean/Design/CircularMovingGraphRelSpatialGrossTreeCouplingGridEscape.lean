/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridOscillation

/-! # Almost sure mesh control of every scalar observable -/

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
variable {f g h k : State → State → ℝ}
variable {V : Set Book} {d : Stamp}
variable {γ : ℝ} {q : Marked → ℝ}

/-- Fourth-power variation of a scalar phase observable. -/
def fourthChange (u : Transition.Jet State) (x z : State) := (u.1 z - u.1 x)^4

/-- A record crosses a fourth-power barrier on some full mesh interval. -/
def crossed (u : Transition.Jet State) (γ : ℝ) (n : ℕ) :=
  excursion (fourthChange u) γ n (10*(n+1))
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The probability of crossing anywhere on the mesh is charged only
by the single fourth-order monitoring cost on occupation space. -/
theorem crossing (j : u ∈ tests y i) (v : 0 ≤ γ) (n : ℕ) :
    P.real (crossed u γ n) * γ ≤ ∫ z, fourthCost y i u n z ∂Q := by
  have := p.finite
  obtain ⟨f,h,k⟩ := p.cost_major j
  have m : Integrable (fourthCost y i u n) Q :=
    h.mono' (p.cost_meas j n).aestronglyMeasurable (k.mono fun _ e => e n)
  apply excursion_bound v m p.time
  intro r l
  let a := tick n r
  let b := tick n (r+1)
  let q (z : Marked) := ‖fourthRate y i u (z.1 a) z.2‖
  have g := p.fourth j
  have c := (p.regularity j).1
  have e : Measurable (Function.uncurry (fourthChange u)) :=
    (((c.comp continuous_snd).sub (c.comp continuous_fst)).pow 4).measurable
  have d := g.maximum (a:=a) (b:=b) e (by simp) (fun _ _ => by positivity)
    (q:=q) (g.rate a).norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => le_abs_self _) (tick_step l).1 γ
  apply d.trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_during _ _)] with z t
  rw [fourthCost,predicted_eq l z t]

/-- For every fixed positive barrier almost every record has at least
one whole mesh on which the barrier is never reached. -/
theorem controlled (j : u ∈ tests y i) (v : 0 < γ) :
    ∀ᵐ z ∂P, ∃ n, z ∉ crossed u γ n := by
  have := p.finite
  let V := {z : Book | ¬∃ n, z ∉ crossed u γ n}
  have e : P.real V * γ ≤ 0 := by
    apply ge_of_tendsto (p.cost_limit j)
    filter_upwards with n
    exact (mul_le_mul_of_nonneg_right (measureReal_mono
      (show V ⊆ crossed u γ (2^n) from fun _ h => Classical.byContradiction fun k => h ⟨_,k⟩)) v.le).trans
        (p.crossing j v.le _)
  have r := nonpos_of_mul_nonpos_left e v
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm r measureReal_nonneg)

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
