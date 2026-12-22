/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpSpeed
public import PlasmaLean.Design.CircularJumpTransport
public import PlasmaLean.Design.CircularJumpCoincide

/-! # Contact at equal energy forces the same winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open scoped RealInnerProductSpace

theorem equal_winding {K B : Map3} {ω b x r β : ℝ}
    (h : MarkedSeed K B ω b) (tr : WindingTrace K B 0 x r β)
    {z : Plane} (hz : tr.X z = B z) : x = ω := by
  obtain ⟨a,ca,vel⟩ := marked_speed h
  obtain ⟨L,cl,lift⟩ := dual_lift h.ak h.imm
  have cb : ContDiff ℝ 1 B := h.gradient ▸ surfaceGrad_smooth h.ak.contDiff h.af.contDiff h.imm
  have df (q) := tr.af.contDiff (n := 1) |>.differentiable one_ne_zero q
  have dg (q) := h.af.contDiff (n := 1) |>.differentiable one_ne_zero q
  refine coincide h tr ⟨z,line_transport h.ak.contDiff cb tr.ax.contDiff
    (show ContDiff ℝ 2 (tr.F-h.F) from tr.af.contDiff.sub h.af.contDiff) ?_
    (fun q => by simpa using tr.jump q) z (ω,1) ca vel L cl ?_ hz⟩
  · intro q v
    rw [Pi.sub_apply,inner_sub_left,tr.dual,h.pot,fderiv_sub (df q) (dg q)]
    rfl
  · intro q
    rw [fderiv_sub (df q) (dg q),map_sub,lift,lift,h.gradient,trace_gradient h tr]
    rfl

end Persist

end PlasmaLean.Circular.Construction.Flow
