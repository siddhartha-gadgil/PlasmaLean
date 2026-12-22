/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadEndpoints
public import PlasmaLean.Design.CircularTraceContact

/-! # Tangent vacuum traces with vanishing meridional circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Stress
open scoped RealInnerProductSpace

theorem zero_trace {A c : ℝ → ℝ → ℝ} {U : Set Space} {B : Space → Space}
    (emb : EmbeddedTorus A c) (op : IsOpen U) (sub : range (torusMap A c) ⊆ U)
    (vac : VacuumField U B)
    (tan : ∀ z, B (torusMap A c z) ∈ (fderiv ℝ (torusMap A c) z).range)
    (zero : ZeroPeriod (torusMap A c) B) :
    ∃ m, TraceForm (torusMap A c) (B ∘ torusMap A c) 1 m := by
  have mem (q) := sub (mem_range_self q)
  have cb (q) := (vac.analyticOnNhd _ (mem q)).continuousAt
  have tor := emb.toPeriodicC2Torus
  obtain ⟨G,d⟩ := tor.exists_torusPotential op
    (vac.contDiffOn.of_le (by norm_num)) vac.curl_eq_zero mem
  have ck := tor.contDiff_torusMap
  have cy : ContDiff ℝ 1 (B ∘ torusMap A c) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    exact ((vac.contDiffOn.contDiffAt (op.mem_nhds (mem q))).of_le (by norm_num)).comp q
      (ck.contDiffAt.of_le (by norm_num))
  refine ⟨toroidalPeriod B A c 0,by simpa using cy,?_,?_,tan,G,?_,?_,?_,?_⟩
  · intro x t
    apply congrArg B
    simpa [Prod.mk_add_mk] using emb.periodicTorus.torusMap_add_θ (x,t)
  · intro x t
    apply congrArg B
    simpa [Prod.mk_add_mk] using emb.periodicTorus.torusMap_add_φ (x,t)
  · rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    have cm : ContDiff ℝ 1 (fun q => innerSL ℝ (B (torusMap A c q))) :=
      (innerSL ℝ (E := Space)).contDiff.comp cy
    have dk : ContDiff ℝ 1 (fderiv ℝ (torusMap A c)) := ck.fderiv_right (by norm_num)
    rw [show fderiv ℝ G = torusForm B A c from funext fun q => (d q).fderiv]
    refine ⟨fun q => (d q).differentiableAt,?_,?_⟩
    · norm_num
    · rw [Nat.cast_one]
      exact cm.clm_comp dk
  · intro x t
    have z : poloidalPeriod B A c 0 = 0 := zero 0
    rw [tor.torusPotential_add_θ cb d x t 0,z,add_zero]
  · exact fun x t => tor.torusPotential_add_φ cb d x t 0
  · intro q v
    rw [(d q).fderiv]
    rfl

end Persist

end PlasmaLean.Circular.Construction.Flow
