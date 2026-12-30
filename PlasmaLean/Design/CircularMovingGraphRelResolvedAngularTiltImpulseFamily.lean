/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulseAxis

/-! # Continuous dependence of the angular test on the direction -/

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

open RelJump

variable {m : Fin 6 → ℝ} {b : Kernel} {a : Symbol} {K : Space → ℝ}

theorem Regular.time (s : Regular b) (ξ : ℝ) (i : Fin 6) :
    Continuous (fun z : Space × Space => deriv (fun t => b t i z.1 z.2) ξ) := by
  let g := fun x : ℝ × Space × Space => b x.1 i x.2.1 x.2.2
  have d (z : Space × Space) : deriv (fun t => b t i z.1 z.2) ξ =
      fderiv ℝ g (ξ,z) (1,0) := by
    have h := ((s i).differentiable (by simp) (ξ,z)).hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_id' ξ).prodMk (hasDerivAt_const ξ z))
    exact h.deriv
  simp_rw [d]
  exact (((s i).continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
    continuous_const

theorem change_family (pm : ∀ i, 0 < m i) (s : Regular b) (ck : Continuous K)
    (t ξ : ℝ) : Family (fun w => change m b K t ξ w) := by
  intro i
  have d : Continuous (fun x : Ray × ℝ × Point => t - ξ - x.2.1) :=
    continuous_const.sub continuous_snd.fst
  have w : Continuous (fun x : Ray × ℝ × Point => (x.1:Space)) :=
    continuous_subtypeVal.comp continuous_fst
  have u := continuous_snd.snd.fst.sub (d.smul w)
  have j := w.prodMk continuous_snd.snd.snd
  exact ((ck.comp u).mul ((factor_smooth pm i).continuous.comp j)).mul
    ((d.mul ((s.time ξ i).comp j)).sub ((s.slice ξ i).continuous.comp j))

theorem flux_family (pm : ∀ i, 0 < m i) (s : Regular b) (ck : Continuous K)
    (t ξ : ℝ) : Family (fun w => rayTest K t w (flux m b ξ w)) := by
  intro i
  have d : Continuous (fun x : Ray × ℝ × Point => t - x.2.1) :=
    continuous_const.sub continuous_snd.fst
  have w : Continuous (fun x : Ray × ℝ × Point => (x.1:Space)) :=
    continuous_subtypeVal.comp continuous_fst
  have u := continuous_snd.snd.fst.sub (d.smul w)
  exact (d.mul (ck.comp u)).mul ((((factor_smooth pm i).continuous).mul
    (s.slice ξ i).continuous).comp (w.prodMk continuous_snd.snd.snd))


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
