/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapResponse

/-! # Local passage to the limit in the Lorentz term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace


abbrev Values := Fiber × Space
abbrev Probe := Space → Values → Species.Momentum → ℝ

/-- Dependence of the streaming test on the measured field and on the
prescribed incident magnetic field. Both observations are local. -/
structure LinearGrowth (ψ : Probe) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  joint : Continuous (fun z : Space × Values × Species.Momentum => ψ z.1 z.2.1 z.2.2)
  size : ∀ x U y, ‖ψ x U y‖ ≤ C*(1 + ‖U‖)
  diff : ∀ x U V y, ‖ψ x U y - ψ x V y‖ ≤ C*‖U-V‖

def capacity (s : Sensors) (L C : ℝ) := Species.μ.real (allSlots L) * (s.v.M*C)

variable {ψ : Probe} {C L : ℝ} {s : Sensors} {P : Parameters}
    {w : Cell} {V U : Space → Values}

theorem capacity_nonneg (s : Sensors) (L : ℝ) (p : 0 ≤ C) : 0 ≤ capacity s L C :=
  mul_nonneg measureReal_nonneg (mul_nonneg s.v.mp p)

theorem LinearGrowth.slot (h : LinearGrowth ψ C) (x : Space) (u : Values) (i : Fin 6) :
    Continuous (fun y => ψ x u (i,y)) :=
  h.joint.comp (continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem LinearGrowth.bound (h : LinearGrowth ψ C) (d : StoppedCell P s L w)
    (x : Space) (u : Values) :
    ‖integralTest (ψ x u) w‖ ≤ capacity s L C * (1+‖u‖) := by
  apply (integralTest_bound d.box d.support (fun y _ => h.size x u y)).trans
  simp only [capacity,mul_assoc,le_refl]

theorem LinearGrowth.stable (h : LinearGrowth ψ C) (d : StoppedCell P s L w)
    (x : Space) (u v : Values) :
    ‖integralTest (ψ x u) w - integralTest (ψ x v) w‖ ≤ capacity s L C * ‖u - v‖ := by
  have a := integralTest_bound (φ := fun y => ψ x u y - ψ x v y)
    d.box d.support (fun y _ => h.diff x u v y)
  rw [integralTest,integralTest,← integral_sub (d.integrable (h.slot x u))
    (d.integrable (h.slot x v))]
  simpa only [integralTest,capacity,mul_sub,mul_assoc] using a

def evalAt (ψ : Probe) (u : Total) (a : Space) (V : Space → Values) (x : Space) :=
  integralTest (ψ x (V x)) (atPoint u (x + a))

theorem LinearGrowth.meas (h : LinearGrowth ψ C) (u : Total) (a : Space)
    (m : Measurable V) : AEStronglyMeasurable (evalAt ψ u a V) volume := by
  have d : Measurable (Function.uncurry (fun (x : Space) (y : Species.Momentum) =>
      u (x + a,y) * ψ x (V x) y)) :=
    ((Lp.stronglyMeasurable u).measurable.comp
      ((measurable_fst.add_const a).prodMk measurable_snd)).mul
      (h.joint.measurable.comp (measurable_fst.prodMk
        ((m.comp measurable_fst).prodMk measurable_snd)))
  refine (d.stronglyMeasurable.integral_prod_right (ν := Species.μ)).aestronglyMeasurable.congr ?_
  filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
    (RelFiber.curry_ae ENNReal.one_ne_top u)] with x r
  apply integral_congr_ae
  filter_upwards [r] with y j
  exact congrArg (· * _) j.symm

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
