/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution
public import PlasmaLean.Design.CircularMovingGraphRelColumnRealize

/-! # Inverse-cube angular scattering through the full reference pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L D M P Z : ℝ} {H : ℝ → Space} {Hm Hp : Space}
    {l r : Seed (charges e)}

/-- Species-specific inverse-cube rates, including zero rates. The same
solution serves every prefix, including the full prescribed pulse. -/
theorem realize_inverse_cube (d : Calibrated) (par : Parameters) (pt : 0 < T)
    (hm : 0 < M) (fuel : M ≤ par.A) (hp : max 215000 Transfer.Sensors.reach ≤ P)
    (f₁ : Fits l M P) (f₂ : Fits r M P) (pz : 0 ≤ Z)
    (me : Measurable H) (bd : ∀ y, ‖H y‖ ≤ D) (tangent : ∀ y, H y 2 = 0)
    (step : ∀ y, H y = if y < 0 then Hm else Hp)
    (large : referenceCap e M P D T par ≤ L)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) :
    ∃ a : Realization T e M P D Z L d par (fun i r => α i / r^3) H l r,
      ∀ t ∈ Icc 0 T, Kinetic.Tested t e L d par (fun i p => α i / ‖p‖^3)
        (Line.electric H (Kinetic.current e L (linePhase a.b a.g)))
        (Line.magnetic H (Kinetic.current e L (linePhase a.b a.g)))
        (lineLaunch l r Z) (linePhase a.b a.g) := by
  let rate (i : Fin 6) (x : ℝ) := α i / x^3
  have m (i) : Measurable (rate i) := by unfold rate; fun_prop
  have c (i) : ContinuousOn (rate i) (Ioi 0) :=
    continuousOn_const.div (continuousOn_id.pow 3) fun _ h => pow_ne_zero _ (mem_Ioi.mp h).ne'
  obtain ⟨a⟩ := realize d par pt hm fuel hp f₁ f₂ pz me bd tangent step m c
    (fun i _ x => div_nonneg (pos i) (pow_nonneg x.le _)) large
    (fun i => ⟨α i,AngleTest.inverse_cube _ (pos i)⟩)
  exact ⟨a,a.solution.throughout pt a.incident a.sing⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
