/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCellFlow

/-! # Uniform velocity error for each phase moment from the exact kinetic density -/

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

open Cuts.PhaseMoment

variable {ε : ℝ} {w : Space → ℝ} {u : Capped W}

namespace Covering

variable (P : Covering u.V u.R ε)

theorem control (c : ContDiff ℝ ∞ w) (v : Space) (t : ℝ) (x : Space) :
    ‖cellFlux u (P.weight w v) t x - u.moment (P.weight w v) t x • v‖ ≤
      ε*u.M*(∫ p, ‖P.weight w v p‖ ∂cap u.R) := by
  let f := P.weight w v
  have j := P.test c v
  have a := ((u.parts j).slice t x).smul_const v
  have b := (u.flows j).slice t x
  have m := (cap_int (R:=u.R) j.continuous).norm
  rw [cellFlux,Cuts.Capped.moment,PhaseMoment.mean,PhaseMoment.mean,
    ← integral_smul_const,← integral_sub b a,← integral_const_mul]
  apply norm_integral_le_of_norm_le (m.const_mul _)
  filter_upwards [u.bd t x] with p hp
  change ‖(f p * u.f t x p) • u.V p - (f p * u.f t x p) • v‖ ≤ ε*u.M*‖f p‖
  by_cases l : f p = 0
  · simp [l]
  have y : ‖u.V p-v‖ ≤ ε :=
    P.close v p (fun z => l (by unfold f; rw [Covering.weight,z,zero_mul]))
  rw [← smul_sub,norm_smul,norm_mul,Real.norm_of_nonneg hp.1.1]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hp.1.2 (norm_nonneg (f p)))
    y (norm_nonneg _) (mul_nonneg (norm_nonneg _) u.nonneg)) ?_
  exact le_of_eq (by ring)

theorem slab (a : Probes D) (z : Surface D) {A U : Set Space}
    (e : Interface W D A U) (h : 0 < ε) (c : ContDiff ℝ ∞ w)
    (v : Space) {b d : ℝ} (q : Jump D A U (u.moment (P.weight w v)) b d) :
    Envelope (fun t => release D u (P.weight w v) t / t) (d*z.loss v)
      (4*a.C*(ε*u.M*(∫ p, ‖P.weight w v p‖ ∂cap u.R))) := by
  obtain ⟨M,m⟩ := u.balance (P.test c v)
  exact z.slab a e m (by norm_num) q
    (mul_nonneg (mul_nonneg h.le u.nonneg) (integral_nonneg fun _ => norm_nonneg _))
    (fun t _ => ae_of_all _ fun x => P.control c v t x)

end Covering

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
