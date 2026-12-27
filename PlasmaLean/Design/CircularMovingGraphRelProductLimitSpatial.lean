/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCentered

/-! # The signed physical law equals the actual spatial source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {T R : ℝ} {K : Set Spacetime} {s : Sensors} {P : Parameters}
    {U : ℕ → Spacetime → Mild.Cell} {u : Spacetime → Mild.Cell} {f : ℕ → ℝ → Total}
    {ψ : Spacetime → Flight.Species.Momentum → ℝ} {c : ℕ → Space}
    {q : Fin 6 → ℝ} {M N Q : ℝ} {b : Calibrated}

/-- At every eligible state, the actual spatial source with its auxiliary
shift removed agrees with the signed sensor law. This identity is for
reaction and transfer, prior to the angular operator. -/
theorem spatial_law
    (a : Mild.Source q T (P.loss + Sensors.shift P) M N Q
      (Mild.combined P (s.theta b) (s.gain b P)))
    (t : ℝ) {w : Total} (box : Box s.v.M w) (fuel : Capped fuels P.A w) :
    ∀ᵐ x, ∀ᵐ y ∂μ, (a.spatial t w - (P.loss + Sensors.shift P) • w : Total) (x,y) =
      s.law b P (atPoint w x) y := by
  filter_upwards [Mild.Pulse.spatial_slice a t w,RelFiber.curry_box ENNReal.one_ne_top box,
    fuel.fiber] with x h l u
  let v := atPoint w x
  change Box s.v.M v at l
  change Ceiling fuels P.A v at u
  let G := Mild.combined P (s.theta b) (s.gain b P) t v
  let r := P.loss + Sensors.shift P
  filter_upwards [h,Mild.combined_eq P (s.theta b) (Sensors.shift P) u (s.gain b P) t,
    s.law_eq b P t l,Lp.coeFn_sub G (r • v),Lp.coeFn_smul r v] with y d i j k e
  rw [d]
  change (G - r • v : Mild.Cell) y = s.law b P v y
  rw [k,Pi.sub_apply,e,Pi.smul_apply,smul_eq_mul]
  exact i.trans j

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
