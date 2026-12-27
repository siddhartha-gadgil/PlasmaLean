/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBulkDilation

/-! # Exact scaling of the ideal energy and its lower bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra

open TraceProduct



open Fields.QSRank


namespace Dilation
variable {L : ℝ}


variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
  (v : TraceVacuum l j A B D E) (H : Space → Space) (N M : Map3) (μ γ p q : ℝ)

/-- Spatially dilated geometry and fields with the same pressure, magnetic
field amplitude and displacement amplitude. The argument is the motion in
reference coordinates. -/
def work (L : ℝ) (u : MotionData) :=
  let I := back L ⁻¹' core v.R v.z
  let O := back L ⁻¹' core v.S v.w
  let F := v.F ∘ back L
  let G := v.G ∘ back L
  let Y := (H+v.correction.Y) ∘ back L
  let P := normalJump (L • Forms.torusMap v.R v.z) N F G
  let Q := normalJump (L • Forms.torusMap v.S v.w) M G Y
  let V := u.2.2.1 ∘ back L
  let W := u.2.2.2.1 ∘ back L
  let Z := L⁻¹ • (u.2.2.2.2 ∘ back L)
  μ⁻¹ * (Load.energy I (frozen V F) + Load.energy (O \ I) (frozen W G) +
    Load.energy Oᶜ Z + Load.potential P u.1 + Load.potential Q u.2.1) +
    γ * p * (∫ x in I, fieldDiv V x ^ 2) +
    γ * q * (∫ x in O \ I, fieldDiv W x ^ 2)

def inertia (L : ℝ) (u : MotionData) :=
  Load.energy (back L ⁻¹' core v.R v.z) (u.2.2.1 ∘ back L) +
    Load.energy (back L ⁻¹' (core v.S v.w \ core v.R v.z)) (u.2.2.2.1 ∘ back L)

theorem inertia_scale (pl : 0 < L) (u : MotionData) :
    inertia v L u = L^3 * (Load.energy (core v.R v.z) u.2.2.1 +
      Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1) := by
  rw [inertia,mass pl v.dom.oi.measurableSet,
    mass pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet),mul_add]

theorem work_scale (pl : 0 < L) (u : MotionData) :
    work v H N M μ γ p q L u = L * action v H N M μ γ p q u := by
  have mi := v.dom.oi.measurableSet
  have mo := v.dom.oo.measurableSet
  have ms := mo.diff mi
  have nj (T J : Map3) (F G : Space → Space) :
      normalJump (L • T) J (F ∘ back L) (G ∘ back L) = L • normalJump T J F G :=
    normalJump_dilate pl T J F G
  unfold work action movedQuadratic
  dsimp only
  rw [← preimage_sdiff,← preimage_compl,curl,curl,energy pl mi,energy pl ms,
    energy pl mo.compl,nj,nj,potential,potential,compression pl mi,compression pl ms]
  ring


def Lower (Λ : ℝ) : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → ∀ u, Admissible v H N M u →
    -Λ * (Load.energy (core v.R v.z) u.2.2.1 +
      Load.energy (core v.S v.w \ core v.R v.z) u.2.2.2.1) ≤ action v H N M μ γ p q u

theorem scaled_lower {Λ : ℝ} (a : Lower v H N M μ p q Λ) (pl : 0 < L)
    (pg : 0 ≤ γ) {u : MotionData} (adm : Admissible v H N M u) :
    -(Λ / L^2) * inertia v L u ≤ work v H N M μ γ p q L u := by
  rw [inertia_scale v pl,work_scale v H N M μ γ p q pl]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a γ pg u adm) pl.le)
  field_simp

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
