/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointCube

/-! # Two planar interfaces with the same physical populations and bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c : ℝ}

open Kernel.Local.Reaction Planar

variable (x : Zone a c 1) (y : Zone a c 0.9) {M P : ℝ}

structure Shared (M P : ℝ) : Prop where
  start : 0 < M
  reach : max 215000 Transfer.Sensors.reach ≤ P
  inner : (inventory x).Cover M P
  outer : (inventory y).Cover M P

theorem shared : ∃ M P, Shared x y M P := by
  obtain ⟨m,l,i⟩ := (inventory x).cover
  obtain ⟨n,k,j⟩ := (inventory y).cover
  refine ⟨max 1 (max m n),max (max 215000 Transfer.Sensors.reach) (max l k),?_,le_max_left _ _,
    i.enlarge _ ?_ ?_,j.enlarge _ ?_ ?_⟩
  · exact zero_lt_one.trans_le (le_max_left _ _)
  all_goals exact le_max_of_le_right (by first | exact le_max_left _ _ | exact le_max_right _ _)

variable {x y}

theorem Shared.enlarge {M' P' : ℝ} (h : Shared x y M P) (m : M ≤ M') (q : P ≤ P') :
    Shared x y M' P' :=
  ⟨h.start.trans_le m,h.reach.trans q,h.inner.enlarge _ m q,h.outer.enlarge _ m q⟩

variable {e Z L D : ℝ} {par : Parameters}
    {α : Fin 6 → ℝ} {H : ℝ → Space} {l r : Seed (charges e)}

/-- The two traces of an incident magnetic step. -/
structure Incident (D : ℝ) (H : ℝ → Space) : Prop where
  meas : Measurable H
  bound : ∀ y, ‖H y‖ ≤ D
  tangent : ∀ y, H y 2 = 0
  step : ∃ Hm Hp, ∀ y, H y = if y < 0 then Hm else Hp

/-- The phase law on every prefix with both exterior states specified. -/
def Interface (a : Preparation) (par : Parameters) (e M P Z L D : ℝ) (α : Fin 6 → ℝ)
    (H : ℝ → Space) (l r : Seed (charges e)) (U V : ℝ → Cell) :=
  ∃ b : Realization 10 e M P D Z L a.p par (fun i r => α i / r^3) H l r,
    let F := linePhase b.b b.g
    let J := Kinetic.current e L F
    (∀ t ∈ Icc 0 10, Kinetic.Tested t e L a.p par (fun i p => α i / ‖p‖^3)
      (Line.electric H J) (Line.magnetic H J) (lineLaunch l r Z) F) ∧
    ∀ᵐ u ∂Planar.slab 10, u.1 < |u.2| → |u.2| < Z-u.1 →
      cellsOf L F u = (if u.2 < 0 then U else V) u.1 ∧
        Line.electric H J u = 0 ∧ Line.magnetic H J u = H u.2

/-- Both pressure steps at the same cap and with the same middle state.
The steps may have unrelated tangential traces. -/
theorem Shared.interfaces (h : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (ha : M ≤ par.A) (hz : 0 < Z) (large : referenceCap e M P D 10 par ≤ L)
    (pos : ∀ i, 0 ≤ α i) {H₁ H₂ : ℝ → Space} (i : Incident D H₁) (j : Incident D H₂) :
    Interface a par e M P Z L D α H₁ (plasmaSeed x e) (plasmaSeed y e)
      (inventory x).cell (inventory y).cell ∧
    Interface a par e M P Z L D α H₂ (plasmaSeed y e) (vacuumSeed (charges e))
      (inventory y).cell 0 := by
  have bound := (referenceCap_lt _ _ _ _ _ _).le.trans large
  have xt := h.inner.fits _ e
  have yt := h.outer.fits _ e
  obtain ⟨_,_,li⟩ := i.step
  obtain ⟨_,_,lj⟩ := j.step
  constructor
  · obtain ⟨b,k⟩ := realize_inverse_cube a.p par (by norm_num : (0:ℝ) < 10)
      h.start ha h.reach xt yt hz.le i.meas i.bound i.tangent li large pos
    refine ⟨b,k,?_⟩
    filter_upwards [b.left_plasma hc hq bound h.inner hz,b.right_plasma hc hq bound h.outer]
      with u a₁ a₂ lo hi
    by_cases d : u.2 < 0
    · rw [ite_eq_left d]
      rw [abs_of_neg d] at lo hi
      exact a₁ (by linarith) (by linarith)
    rw [ite_eq_right d]
    rw [abs_of_nonneg (not_lt.mp d)] at lo hi
    exact a₂ lo hi
  · obtain ⟨b,k⟩ := realize_inverse_cube a.p par (by norm_num : (0:ℝ) < 10)
      h.start ha h.reach yt (fits_vacuum (charges e) h.start.le P) hz.le j.meas j.bound j.tangent lj large pos
    refine ⟨b,k,?_⟩
    filter_upwards [b.left_plasma hc hq bound h.outer hz,b.right_vacuum]
      with u a₁ a₂ lo hi
    by_cases d : u.2 < 0
    · rw [ite_eq_left d]
      rw [abs_of_neg d] at lo hi
      exact a₁ (by linarith) (by linarith)
    rw [ite_eq_right d]
    rw [abs_of_nonneg (not_lt.mp d)] at lo hi
    exact a₂ lo hi

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
