/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFluxPull

/-! # Green identities for the transported domains -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth

variable {b φ : Space → ℝ}

variable {Ψ : Space ≃ₜ Space}

def movedFlux (Ψ : Space ≃ₜ Space) (i : CurvedFace) (A : Space → Space) :=
  ∫ q, flux i (fluxPull Ψ A) q ∂cellMeasure

def movedGreen (Ψ : Space ≃ₜ Space) (i : CurvedFace) (b φ : Space → ℝ) :=
  movedFlux Ψ i (greenVector b φ)

theorem fluxPull_compact (Ψ : Space ≃ₜ Space) {A : Space → Space} (k : HasCompactSupport A) :
    HasCompactSupport (fluxPull Ψ A) := by
  apply (k.comp_homeomorph Ψ).mono
  intro x h
  exact fun e => h (by simp [fluxPull,show A (Ψ x) = 0 from e])

variable (h : RegularMove Ψ)
include h

theorem RegularMove.gauss (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) {A : Space → Space} (ca : ContDiff ℝ 1 A) :
    (∫ x in Ψ '' core i.R i.z, fieldDiv A x) = -movedFlux Ψ i A := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  rw [h.div_change op.measurableSet ca]
  exact core_gauss i oi axis ci (flux_divergence (h.smooth.of_le (by norm_num)) h.invert ca).1

/-- Green's second identity for the core, with the chart orientation. -/
theorem RegularMove.green_core (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in Ψ '' core i.R i.z, b x * fieldDiv (gradient φ) x) -
      (∫ x in Ψ '' core i.R i.z, φ x * fieldDiv (gradient b) x) =
      -movedGreen Ψ i b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  exact h.gauss i oi axis ci d

/-- Green's second identity for the shell, with the chart orientation. -/
theorem RegularMove.green_shell (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (axis : circle 0 ∈ core i.R i.z) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), b x * fieldDiv (gradient φ) x) -
      (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), φ x * fieldDiv (gradient b) x) =
      movedGreen Ψ i b φ - movedGreen Ψ o b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  rw [h.div_change ((op o).measurableSet.diff (op i).measurableSet) d]
  exact shell_gauss i o oi oo ci co axis nest
    (flux_divergence (h.smooth.of_le (by norm_num)) h.invert d).1

/-- Green's second identity for the exterior, with the chart orientation. -/
theorem RegularMove.green_exterior (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (cb : ContDiff ℝ 3 b) (kb : HasCompactSupport b)
    (c : ContDiff ℝ 3 φ) (k : HasCompactSupport φ) :
    (∫ x in Ψ '' (core i.R i.z)ᶜ, b x * fieldDiv (gradient φ) x) -
      (∫ x in Ψ '' (core i.R i.z)ᶜ, φ x * fieldDiv (gradient b) x) =
      movedGreen Ψ i b φ := by
  rw [green_integral _ cb kb c k]
  have d : ContDiff ℝ 1 (greenVector b φ) :=
    (compactPotential cb kb).pair_reg (compactPotential c k)
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  rw [h.div_change op.measurableSet.compl d]
  exact exterior_gauss i oi axis ci
    (flux_divergence (h.smooth.of_le (by norm_num)) h.invert d).1
    (fluxPull_compact Ψ (kb.smul_right.sub k.smul_right))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
