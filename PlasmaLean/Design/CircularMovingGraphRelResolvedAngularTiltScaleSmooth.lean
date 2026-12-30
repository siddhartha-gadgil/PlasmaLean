/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleDirection

/-! # Joint smoothness across the zero-frequency cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

theorem smooth (pm : 0 < m) (tr : Transverse m ℓ a) (cut : Cut χ ρ D)
    (h : Approximation r R M N ε f) (α : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Space × Space => scaled m α ℓ χ f z.1 z.2.1 z.2.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases p : x.2.2 = 0
  · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    have m : ContinuousAt (fun z : ℝ × Space × Space => ‖z.2.2‖) x := by fun_prop
    filter_upwards [m.eventually (gt_mem_nhds (by simpa [p] using cut.pos :
      (fun z : ℝ × Space × Space => ‖z.2.2‖) x < ρ))] with t b
    simp [scaled,cut.low _ (le_of_lt b)]
  have i : ContDiffAt ℝ ∞ (fun x : ℝ × Space × Space => ‖x.2.2‖) x :=
    contDiffAt_snd.snd.norm ℝ p
  have j : ContDiffAt ℝ ∞ (fun x : ℝ × Space × Space => ‖V m x.2.2‖) x :=
    ((V_smooth pm).contDiffAt.comp x contDiffAt_snd.snd).norm ℝ (speed_ne pm p)
  have n : ContDiffAt ℝ ∞ (fun x : ℝ × Space × Space => α / ‖x.2.2‖^3) x :=
    contDiffAt_const.div (i.pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr p))

  have t : ContDiffAt ℝ ∞ (fun x : ℝ × Space × Space => z x.2.2 x.2.1) x :=
    (contDiffAt_snd.snd.inner ℝ contDiffAt_snd.fst).neg.div i (norm_ne_zero_iff.mpr p)
  exact (((cut.smooth.contDiffAt.comp x i).mul n).mul
    (((V_smooth pm).contDiffAt.comp x contDiffAt_snd.snd).inner ℝ
      (tr.smooth.contDiffAt.comp x contDiffAt_snd.fst))).mul
      (h.smooth.contDiffAt.comp x (j.prodMk ((n.mul contDiffAt_fst).prodMk t)))

theorem response_smooth (h : Approximation r R M N ε f) (v t : ℝ) :
    ContDiff ℝ ∞ (f v t) :=
  h.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem response_time (h : Approximation r R M N ε f) (v q : ℝ) :
    ContDiff ℝ ∞ (fun t => f v t q) :=
  h.smooth.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
