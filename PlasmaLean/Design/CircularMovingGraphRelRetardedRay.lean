/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedSplit

/-! # Streaming a scalar test back along a null ray -/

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

variable {m q : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}

/-- Test a smooth final probe along the incoming null cone. -/
def rayTest (K : Space → ℝ) (t : ℝ) (w : Space) (a : Fin 6 → Space → ℝ) :
    Weight := fun i z => (t-z.1) * K (z.2.1 - (t-z.1) • w) * a i z.2.2

theorem ray_smooth (c : ContDiff ℝ 1 K) (t : ℝ) (w : Space) {a : Fin 6 → Space → ℝ}
    (l : ∀ i, ContDiff ℝ 1 (a i)) (i : Fin 6) : ContDiff ℝ 1 (rayTest K t w a i) := by
  have r : ContDiff ℝ 1 (fun z : ℝ × Point => t-z.1) := contDiff_const.sub contDiff_fst
  exact (r.mul (c.comp (show ContDiff ℝ 1 (fun z : ℝ × Point =>
    z.2.1 - (t-z.1) • w) by fun_prop))).mul
    ((l i).comp (contDiff_snd.comp contDiff_snd))

theorem normal_slot (pm : ∀ i, 0 < m i) (e : Smooth b) (w : Space) (i : Fin 6) :
    ContDiff ℝ 1 (normal m b i w) :=
  by
    have d : ContDiff ℝ 2 (fun x : Space => (w,x)) := contDiff_const.prodMk contDiff_id
    exact ((normal_smooth pm e i).comp d).of_le (by norm_num)

theorem ray_deriv (c : ContDiff ℝ 1 K) (t : ℝ) (w : Space) {a : Fin 6 → Space → ℝ}
    (l : ∀ i, ContDiff ℝ 1 (a i)) (i : Fin 6) (s : ℝ) (y p v F : Space) :
    fderiv ℝ (rayTest K t w a i) (s,y,p) (1,v,F) =
      -(K (y-(t-s) • w) * a i p) +
      (t-s) * (fderiv ℝ K (y-(t-s) • w) (w+v) * a i p +
        K (y-(t-s) • w) * fderiv ℝ (a i) p F) := by
  let z : ℝ × Point := (s,y,p)
  let x := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let q := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have j := ((ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt (x:=z)).const_sub t
  have d := x.hasFDerivAt.sub (j.smul_const w)
  have h := (j.mul (((c.differentiable one_ne_zero) _).hasFDerivAt.comp z d)).mul
    ((((l i).differentiable one_ne_zero) _).hasFDerivAt.comp z q.hasFDerivAt)
  rw [show fderiv ℝ (rayTest K t w a i) z = _ from h.fderiv]
  simp [x,q,z,Function.comp_def]
  ring

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
