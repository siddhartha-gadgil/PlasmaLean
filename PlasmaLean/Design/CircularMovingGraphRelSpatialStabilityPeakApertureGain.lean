/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAperture

/-! # Equality of the six-species gains on physically occupied states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample


open FieldData


namespace Aperture

variable {T L R M A F D : ℝ} {d : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {hd : Collision.A+7000 ≤ D} {b : Calibrated} {P : Parameters}
    {q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {N Q δ : ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {B : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

theorem fibers {w : Total} (supp : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 A → w z = 0) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall (0:Space) A → atPoint w x y = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod supp,RelFiber.curry_ae ENNReal.one_ne_top w] with x j k
  filter_upwards [j,k] with y e i a
  exact i.trans (e a)

theorem identify {c : Cell} {s : Sensors} (box : Box s.v.M c) (fuel : Ceiling fuels P.A c)
    (r : Exact s b P c) (t : ℝ) :
    ∀ᵐ y ∂Species.μ, combined P (s.theta b) (s.gain b P) t c y -
      (P.loss + Sensors.shift P)*c y = rawLaw b P c y := by
  filter_upwards [combined_eq P (s.theta b) (Sensors.shift P) fuel (s.gain b P) t,
    s.law_eq b P t box,r.law] with y k j i
  exact k.trans (j.trans i)

variable (old : Source q T (P.loss+Sensors.shift P) P.A N Q
    (combined P ((Sensors.radial _ d F hi).theta b) ((Sensors.radial _ d F hi).gain b P)))
    (new : Source q T (P.loss+Sensors.shift P) P.A N Q
    (combined P ((Sensors.radial _ d D hd).theta b) ((Sensors.radial _ d D hd).gain b P)))

theorem equal_gain {w : Total} (box : Box M w) (fuel : Capped fuels P.A w)
    (coarse : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → w z = 0) (fl : L ≤ F)
    (supp : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 A → w z = 0) (wide : A ≤ D) (t : ℝ) :
    old.gain h δ t w = new.gain h δ t w := by
  have eq : old.spatial t w = new.spatial t w := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (Lp.stronglyMeasurable _).measurable)).mpr
    filter_upwards [RelFiber.curry_box ENNReal.one_ne_top box,fuel.fiber,fibers coarse,fibers supp,
      RelFiber.lift_ae ENNReal.one_ne_top old.joint old.lip old.zero t w,
      RelFiber.lift_ae ENNReal.one_ne_top new.joint new.lip new.zero t w] with x i j c a o n
    have u := identify i j (read (b := b) (d := d) (hd := hi) i j c fl) t
    have v := identify i j (read (b := b) (d := d) (hd := hd) i j a wide) t
    filter_upwards [o,n,u,v] with y g k l r
    exact g.symm.trans ((sub_left_inj.mp (l.trans r.symm)).trans k)
  rw [Source.gain,Source.gain,rotateGain,rotateGain,eq]

end Aperture
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
