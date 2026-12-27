/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveSign
public import PlasmaLean.Design.CircularMovingGraphCoilGalerkin
public import PlasmaLean.Design.CircularMovingGraphTraceMass

/-! # Effective energy completion of the realized ideal action -/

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



variable (hc : ContinuousOn H K)


theorem completion {Λ c : ℝ} (a : Lower v H N M μ p q Λ) (bound : Λ + 1 ≤ c)
    (pg : 0 ≤ γ)
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    ∃ Q : QuadraticForm ℝ (motions v H N M hc),
      (∀ u, Q u = action v H N M μ γ p q u.val) ∧
      ∃ s : ShiftCompletion (kineticMap v H N M hc 1) Q c, Active.Dynamics s ∧
        ((∀ w, 0 ≤ Active.potential s w) ↔ ∀ u, Admissible v H N M u →
          0 ≤ action v H N M μ γ p q u) := by
  obtain ⟨B,_,b⟩ := stiffness v H N M μ γ p q hc one_pos LinearMap.id ci co
  let Q := LinearMap.BilinMap.toQuadraticMap B
  have eq (u) : Q u = action v H N M μ γ p q u.val := by
    change B u u = _
    rw [b,work_scale v H N M μ γ p q one_pos,one_mul]
    rfl
  have lower (u : motions v H N M hc) : ‖kineticMap v H N M hc 1 u‖^2 ≤
      Q u + c*‖kineticMap v H N M hc 1 u‖^2 := by
    rw [kineticMap_norm v H N M hc one_pos,eq]
    have h := scaled_lower v H N M μ γ p q a one_pos pg
      (show Admissible v H N M u.val from u.property)
    rw [work_scale v H N M μ γ p q one_pos,one_mul,one_pow,div_one] at h
    linarith only [h,mul_le_mul_of_nonneg_right bound (inertia_nonneg v 1 u.val)]
  let s := shift_completion _ Q c lower
  refine ⟨Q,eq,s,Active.dynamics s,(Active.sign s).trans ?_⟩
  simp_rw [eq]
  exact ⟨fun h u a => h ⟨u,a⟩,fun h u => h u.val u.property⟩

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
