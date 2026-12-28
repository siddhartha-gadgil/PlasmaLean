/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneReset

/-! # A pointwise source bound without dependence on the input box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

open Kernel.Local.Reaction (Parameters lossU birthU)

open Kernel.Local.Reaction (Parameters)
namespace Sensors
variable (s : Sensors) (b : Calibrated) (P : Parameters)

theorem gain_upper (t : ℝ) {R : ℝ} (l : reach ≤ R) (u : Cell) :
    ∀ᵐ y ∂μ, s.gain b P t u y - shift P * u y ≤ growth b P ∧
      (y.1 ∈ fuels ∨ y.2 ∉ closedBall (0:Space) R →
        s.gain b P t u y - shift P * u y ≤ 0) := by
  obtain ⟨a,o,k⟩ := (max_le_iff.mp l).imp_right max_le_iff.mp
  let A := s.alphaRate b
  let B := s.coldRate b P
  let C := s.hotRate b
  have m : (A.max:ℝ) + ((B.max:ℝ)+(C.max:ℝ)) = shift P := rfl
  have g : A.J*Window.ceiling b.ash +
    (B.J*Window.ceiling b.low + C.J*Window.ceiling b.high) = growth b P := rfl
  filter_upwards [s.w.reset_upper b.ash 4 3 A t a u (by simp [fuels]),
    s.v.reset_upper b.low 2 2 B t o u (by simp [fuels]),
    s.v.reset_upper b.high 2 2 C t k u (by simp [fuels]),
    Lp.coeFn_add (A.gain t u) (B.gain t u+C.gain t u),
    Lp.coeFn_add (B.gain t u) (C.gain t u)] with y p q r j k
  change (A.gain t u+(B.gain t u+C.gain t u) : Cell) y - shift P * u y ≤ growth b P ∧
    (y.1 ∈ fuels ∨ y.2 ∉ closedBall 0 R →
      (A.gain t u+(B.gain t u+C.gain t u) : Cell) y - shift P * u y ≤ 0)
  rw [← m,← g,j,Pi.add_apply,k,Pi.add_apply,add_mul,add_mul,add_sub_add_comm,
    add_sub_add_comm (B.gain t u y)]
  exact ⟨add_le_add p.1 (add_le_add q.1 r.1),fun h =>
    add_nonpos (p.2 h) (add_nonpos (q.2 h) (r.2 h))⟩

end Sensors
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
