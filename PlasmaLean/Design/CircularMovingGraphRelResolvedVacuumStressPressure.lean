/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressMoment

/-! # The three occupied launch slots obey the same angular lower bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {a : Preparation} {c : ℝ} {x : Zone a c 1}
    {q l P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}

theorem aggregate (u : (calibrated x).Physical q l P Rₘ C j S) (hl : 0 < l)
    {e : Space} (n : ‖e‖ = 1) :
    let b := calibrated x
    let k := b.moments l
    (-(2/5)) * b.number l P S * k.total ≤ tensor (k.adjust weights l) (axes S) e * k.Q := by
  intro b k
  let c := k.adjust weights l
  let N := b.number l P S
  have i := moment (a:=k.deuteron q l j) (c:=c) (b:=axes S) (N:=N)
    (deuterium x) (show (0:ℝ)<1/2 by norm_num) hl (fun y => (u.D.value y).1) n
  have t := moment (a:=0) (c:=c) (b:=axes S) (N:=N)
    (tritium x) (show (0:ℝ)<1/2 by norm_num) hl (fun y => (u.T.value y).1) n
  have o := moment (a:=k.electron q l j) (c:=c) (b:=axes S) (N:=N)
    (electrons x) zero_lt_one hl (fun y => (u.E.value y).1) n
  change -(2/5) * N * ((R b.D.law b.D.mass l + R b.T.law b.T.mass l)/2 +
      R b.E.law b.E.mass l) ≤ tensor c (axes S) e *
    ((R₂ b.D.law b.D.mass l + R₂ b.T.law b.T.mass l)/2 + R₂ b.E.law b.E.mass l)
  dsimp only [b]
  linarith only [i,t,o]

theorem lower (u : (calibrated x).Physical q l P Rₘ C j S) (hl : 0 < l)
    {e : Space} (n : ‖e‖ = 1) :
    -(2/5) * (P + thirdTrace S) ≤ ⟪S e,e⟫ - thirdTrace S := by
  have h := aggregate u hl n
  let k := (calibrated x).moments l
  change -(2/5)*k.count l (P + thirdTrace S) * k.total ≤
    tensor (k.adjust weights l) (axes S) e * k.Q at h
  rw [Moments.adjusted,deviator,n,one_pow,mul_one,Moments.count] at h
  have := k.total_pos
  have := k.quad
  field_simp at h
  linarith

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
