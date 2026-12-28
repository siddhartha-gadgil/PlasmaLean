/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionCompare

/-! # Coercivity and vanishing of one third of the charged trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

open MeteredRun Planar.Kinetic
variable {P : Parameters} {M L : ℝ} {u : Cell} {X : Space}

/-- A fixed orthonormal basis used to take the trace. -/
def axes : OrthonormalBasis (Fin 3) ℝ Space := EuclideanSpace.basisFun _ _

/-- Charged uncentred momentum pressure, in pascals, one third of the trace.
This definition allows anisotropy. -/
def scalar (w : Cell) : ℝ := (∑ j, charged w (axes j) (axes j)) / 3

/-- A scalar vacuum has vanishing charged momentum flux. -/
theorem vacuum_row (a : Packed P M L u) (z : scalar u = 0) (Y : Space) :
    charged u (axes 0) Y = 0 := by
  rw [scalar,Fin.sum_univ_three] at z
  have h : charged u (axes 0) (axes 0) = 0 := by
    linarith only [z,charged_nonneg a (axes 0),charged_nonneg a (axes 1),charged_nonneg a (axes 2)]
  rw [charged] at h
  have t := (mul_eq_zero.mp h).resolve_left unit_positive.ne'
  have p : axes 0 ≠ 0 := norm_ne_zero_iff.mp ((axes.norm_eq_one 0).trans_ne one_ne_zero)
  have v (i) := vacuum a i p
  have b (i) := nonneg a i (axes 0)
  rw [charged,
    v 0 (by linarith only [t,b 0,b 1,b 2,b 3,b 4]) Y,
    v 1 (by linarith only [t,b 0,b 1,b 2,b 3,b 4]) Y,
    v 3 (by linarith only [t,b 0,b 1,b 2,b 3,b 4]) Y,
    v 2 (by linarith only [t,b 0,b 1,b 2,b 3,b 4]) Y,
    v 4 (by linarith only [t,b 0,b 1,b 2,b 3,b 4]) Y]
  ring

/-- The same coefficient works on all five channels and all cells
inside the common density box and momentum cap. -/
theorem charged_compare (h : X ≠ 0) (Y : Space) {ε : ℝ} (e : 0 < ε)
    (M L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : Parameters} {w : Cell}, Packed P M L w →
      charged w Y Y ≤ n * charged w X X + ε := by
  let δ := ε / (5*pressureUnit)
  have pu := unit_positive
  have pd : 0 < δ := by unfold δ; positivity
  have q := compare h Y 0 pd M L
  filter_upwards [q,compare h Y 1 pd M L,compare h Y 3 pd M L,
    compare h Y 2 pd M L,compare h Y 4 pd M L] with n a b c d f P w u
  have l := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (a u) (b u)) (c u)) (d u)) (f u)) pu.le
  have z : δ * (5*pressureUnit) = ε := div_mul_cancel₀ _ (by positivity)
  unfold charged
  linarith only [l,z]

/-- A fixed positive scalar pressure floor forces a positive directional
floor. No spherical symmetry or independent hypothesis on anisotropy is used. -/
theorem coercive (h : X ≠ 0) (M L : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {P : Parameters} {w : Cell}, Packed P M L w →
      p ≤ scalar w → δ ≤ charged w X X := by
  have q (j) := charged_compare h (axes j) (half_pos hp) M L
  obtain ⟨n,hn,u,v,w⟩ := ((eventually_gt_atTop (0:ℕ)).and ((q 0).and ((q 1).and (q 2)))).exists
  have a : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨(p/2)/n,by positivity,?_⟩
  intro P z b m
  rw [scalar,Fin.sum_univ_three] at m
  rw [div_le_iff₀' a]
  linarith only [m,u b,v b,w b]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
