/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxMotion
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxProbe

/-! # The moving-test residual on a finite-perimeter observation set -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}


namespace Probes

variable (a : Probes D) (l : T ∈ Ioc (0:ℝ) 1)

theorem full_variation (l : T ∈ Ioc (0:ℝ) 1) :
    (∫ x, ‖fderiv ℝ (a.g T) x‖) ≤ 4*a.C := by
  refine le_trans (le_of_eq (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm)
    (a.variation T l)
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ (mt (@a.sub T l x) hx),norm_zero]

theorem probe_error {Y : ℝ → Space → ℝ} (l : T ∈ Ioc (0:ℝ) 1)
    (sub : D ⊆ W) (n : 0 ≤ M) (m : Measurable (Y t))
    (b : ∀ᵐ x ∂volume.restrict W, ‖Y t x‖ ≤ M) :
    ‖mass D Y t - testMass (a.g T) Y t‖ ≤ M * (a.C*T^2) :=
  (mass_error a.regular m (ae_restrict_of_ae_restrict_of_subset sub b)
    (a.smooth T l).continuous (a.sub T l) (a.range T l)).trans
      (mul_le_mul_of_nonneg_left (a.error T l) n)

theorem residual (l : T ∈ Ioc (0:ℝ) 1) (f : Frame W T H (a.g T) v)
    (p : Balance W H M ρ S J) (sub : D ⊆ W) (n : 0 ≤ K)
    (m : ∀ u ∈ Icc 0 H, ∀ᵐ x ∂volume.restrict W, ‖J u x - ρ u x • v‖ ≤ K)
    (s : ℝ) (h : s ∈ Icc 0 T) (t : ℝ) (y : t ∈ Icc s T) :
    |testMass (shift (a.g T) T v s) S t + testFlux (shift (a.g T) T v s) J t -
      mass D S t - testMass (tangent (a.g T) T v s) ρ t| ≤
      4*a.C*K + 4*a.C*(T*‖v‖)*M + M*(a.C*T^2) := by
  have u : t ∈ Icc 0 H := ⟨h.1.trans y.1,y.2.trans f.ready.2⟩
  have i := a.probe_error (Y:=S) (t:=t) l sub p.pos
    (p.measurable.comp (measurable_const.prodMk measurable_id)) (p.source t u)
  have j := (f.current_bound p h u n (m _ u)).trans
    (mul_le_mul_of_nonneg_right (a.full_variation l) n)
  have k := (f.source_bound p h u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (a.full_variation l) (mul_nonneg l.1.le (norm_nonneg _))) p.pos)
  rw [Real.norm_eq_abs,abs_le] at i j k
  rw [abs_le]
  constructor <;> linarith only [i,j,k]

end Probes

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
