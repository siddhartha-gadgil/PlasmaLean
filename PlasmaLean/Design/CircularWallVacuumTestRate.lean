/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSmoothLimit

/-! # Weak derivative of the vacuum flux against closed tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

theorem SmoothPath.vacuum_test_rate {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space}
    (h : SmoothPath Φ) (cp : IsCompact D) {Y : Space → Space} (vac : VacuumField U Y)
    (sub : D ⊆ U) {b v : ShellL2 D} (rate : ⇑b =ᵐ[volume.restrict D] referenceRate Φ Y)
    (proj : ShellProjection D b v) {F : Space → Space} (test : ClosedTest D F) :
    Tendsto (fun s => (∫ x in D, inner ℝ ((Y - pushField (Φ s).symm Y) x) (F x))/s)
      (𝓝[≠] (0:ℝ)) (𝓝 (∫ x in D, inner ℝ (v x) (F x))) := by
  obtain ⟨reg,zero⟩ := inverse_discrepancy vac sub Φ h.start h.forward h.backward
  obtain ⟨a,a₀,lim,val,eq⟩ := strong_slope cp (fun s => Y - pushField (Φ s).symm Y) reg zero
  have e : b = a₀ := Lp.ext (rate.trans val.symm)
  rw [(null_iff cp b v).mp proj.residual F test,e,← shell_inner _ (test.mem cp)]
  apply (lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (test.mem cp).toLp F))).congr'
  filter_upwards [eq] with s es
  rw [shell_inner,div_eq_inv_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [es] with x hx
  rw [hx,Pi.smul_apply,real_inner_smul_left]

end Persist

end PlasmaLean.Circular.Construction.Flow
