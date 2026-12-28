/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridCells

/-! # A uniform modulus of continuity from one controlled mesh -/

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
variable {ε : ℝ} {z : Book} {j : ℕ}

/-- Bound the variation to the beginning of one controlled interval. -/
theorem cell_control (e : 0 < ε) (h : z ∉ crossed u (ε^4) n)
    (v : j < 10*(n+1)) (x : a ∈ Icc (tick n j) (tick n (j+1))) :
    dist (u.1 (z a)) (u.1 (z (tick n j))) < ε := by
  have l : (u.1 (z a) - u.1 (z (tick n j)))^4 < ε^4 := by
    by_contra! k
    exact h (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr v,⟨a,x,k⟩⟩⟩)
  apply lt_of_pow_lt_pow_left₀ 4 e.le
  rwa [Real.dist_eq,Even.pow_abs (by norm_num : Even 4)]

/-- The two readouts lie in equal or adjacent cells. At most three
changes from a cell endpoint suffice to bound their separation. -/
theorem mesh_modulus (e : 0 < ε) (h : z ∉ crossed u (ε^4) n)
    (k : dist a b < 1 / (n+1:ℝ)) :
    dist (u.1 (z a)) (u.1 (z b)) < 3 * ε := by
  obtain ⟨j,l,v⟩ := in_cell n a
  obtain ⟨m,r,w⟩ := in_cell n b
  have t : dist (instant a) (instant b) < 1 / (n+1:ℝ) := by
    rw [instant,instant,Rat.dist_cast]
    exact k
  have x := cell_gap l r v w t
  have y := cell_gap r l w v (by rwa [dist_comm])
  have d : dist (u.1 (z (tick n j))) (u.1 (z (tick n m))) < ε := by
    rcases lt_trichotomy j m with s|s|s
    · have g : m = j+1 := le_antisymm x s
      rw [g,dist_comm]
      exact cell_control e h l (right_mem_Icc.mpr (tick_step l).1)
    · simpa [s] using e
    have g : j = m+1 := le_antisymm y s
    rw [g]
    exact cell_control e h r (right_mem_Icc.mpr (tick_step r).1)
  refine (dist_triangle _ (u.1 (z (tick n j))) _).trans_lt ?_
  have c := dist_triangle (u.1 (z (tick n j))) (u.1 (z (tick n m))) (u.1 (z b))
  rw [dist_comm (u.1 (z (tick n m)))] at c
  linarith only [c,d,cell_control e h l v,cell_control e h r w]

/-- Almost all rational histories are uniformly continuous for the
specified scalar test. Countably many positive thresholds suffice. -/
theorem Ledger.scalar_uniform (p : Ledger D y i univ P Q) (j : u ∈ tests y i) :
    ∀ᵐ z ∂P, UniformContinuous (fun a => u.1 (z a)) := by
  have c (m : ℕ) := p.controlled j (show 0 < (1 / (m+1:ℝ))^4 by positivity)
  filter_upwards [ae_all_iff.mpr c] with z h
  rw [Metric.uniformContinuous_iff]
  intro δ d
  obtain ⟨m,r⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (gt_mem_nhds (show 0 < δ / 3 by positivity)) |>.exists
  obtain ⟨n,l⟩ := h m
  refine ⟨1 / (n+1:ℝ),by positivity,fun _ _ v => ?_⟩
  exact (mesh_modulus (by positivity : 0 < 1 / (m+1:ℝ)) l v).trans (by linarith only [r])

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
