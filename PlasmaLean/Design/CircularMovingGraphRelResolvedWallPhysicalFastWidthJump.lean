/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthBarrier

/-! # Thin-layer obstruction in terms of the jump of the magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open Onset.Sensor Forms

/-- The slab calculation uses the actual jump of the two tangential traces. -/
theorem jump_sq (J : Gaps u) (p : Plane) :
    J.G ((outerFace v).F p) = ‖sheet v p‖^2 := by
  let n := -(outerFace v).n p
  let Δ := discontinuity v (Onset.Sensor.chart v p)
  have un : ‖n‖ = 1 := by unfold n; rw [norm_neg,(outerFace v).unit]
  have orth : ⟪Δ,n⟫ = 0 := by
    obtain ⟨_,_,_,a,b⟩ := PlanarCap.tangential v.wall p
    rw [v.wall.last] at a b
    change ⟪(v.H + v.v.correction.Y) (torusMap v.v.S v.v.w p) - v.v.G (torusMap v.v.S v.v.w p),
      -movedNormal v.Ψ v.o p⟫ = 0
    rw [inner_neg_right,inner_sub_left,a,b,sub_zero,neg_zero]
  rw [J.last_trace (outer_point u p),norm_sub_rev,sheet,face_chart]
  change ‖Δ‖^2 = ‖Fields.cross n Δ‖^2
  rw [← real_inner_self_eq_norm_sq (Fields.cross n Δ),cross_dot,orth,zero_mul,sub_zero,
    real_inner_self_eq_norm_sq,un,one_pow,one_mul,real_inner_self_eq_norm_sq]

def obstruction (v : Device τ β) (q : ℝ) (p : Plane) :=
  127 * ‖sheet v p‖ / (4 * q * (28.8 + ‖sheet v p‖^2/8))

theorem obstruction_pos (v : Device τ β) (pq : 0 < q) (p : Plane) :
    0 < obstruction v q p := by
  have n := norm_pos_iff.mpr (sheet_nonzero v p)
  unfold obstruction
  positivity

/-- A positive lower bound for *all* sufficiently thin relative layers,
regardless of the family chosen to enforce the kinetic cap. -/
theorem jump_barrier (J : Gaps u) (pq : 0 < q) (m : 0 ≤ M)
    (p : Plane) {a : ℝ} (pa : 0 < a) (cheap : a < obstruction v q p) :
    ∃ δ > (0:ℝ), ∀ {w Λ : ℝ}, w/Λ ≤ δ →
    ∀ {c : ℝ} {x : Zone v.a c 1} {b : Family J x q M 10}
      {W : Set Space} {D : ℝ → Ray.MatrixField}, Loaded b W D w Λ → a < w := by
  refine barrier J pq m (outer_point u p) pa ?_
  rwa [floor,jump_sq,sheet_value]

/-- In particular the exact attainable width does not approach zero.
The choice of the phase cap was made before r, but the proof even
allows that cap to vary. -/
theorem Fixed.lower {b : Family J x q M 10} {δ : ℝ}
    (g : Fixed b W D δ) (pq : 0 < q) (m : 0 ≤ M)
    (p : Plane) {a : ℝ} (pa : 0 < a) (cheap : a < obstruction v q p) :
    ∃ δ' ∈ Ioc (0:ℝ) δ, ∀ r ∈ Ioc (0:ℝ) δ',
      a < threshold J x q r (D r) := by
  obtain ⟨h,k,s⟩ := jump_barrier J pq m p pa cheap
  refine ⟨min δ h,⟨lt_min g.radius.1 k,min_le_left _ _⟩,?_⟩
  intro r hr
  obtain ⟨i,j⟩ := le_min_iff.mp hr.2
  obtain ⟨e,⟨d⟩⟩ := g.endpoint ⟨hr.1,i⟩
  have p₀ := hr.1
  have p₁ := e.1
  exact s (by rw [show threshold J x q r (D r) / (threshold J x q r (D r) / r) = r from
    by field_simp]; exact j) d

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
