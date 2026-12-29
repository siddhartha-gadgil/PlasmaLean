/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealBounds

/-! # Global linear fixed-wall stability at diluted pressure and physical permeability -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

open Bath.Burn.Rel.Mild.Pulse.Spatial Stress
namespace Dilated

namespace Physical
open Device.LaunchSI Bath.Burn Bath.Burn.Rel Bath.Burn.Rel.Mild
open GraphMetric.Dilation WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L a : ℝ} (pl : 0 < L)

/-- Global stability of the linear ideal system with mass densities
ρ/a² and σ/a² and pressures p/a² and q/a². The norm on velocities
is the physical mass norm. The sheet estimate retains its a² cost. -/
structure Stable (a : ℝ) : Prop where
  injective : Function.Injective (embed s pl a)
  dense : DenseRange (embed s pl a)
  graph_norm : ∀ x, form s L a x + (L^2)⁻¹ * ‖embed s pl a x‖^2 = L^3 * ‖x‖^2 / a^2
  nonnegative : ∀ x, 0 ≤ form s L a x
  core : DenseRange s.i ∧ ∀ y, Represents e pl a (s.i y) (L • first y) (L • last y)
    (Dilation.stretch L (X y)) (Dilation.stretch L (Y y))
  classical : ∀ f g P Q, Dilation.ScaledMotion L i o Ψ f g P Q →
    ∃ y, Represents e pl a (s.i y) f g P Q
  start : ∀ z, solve e pl a 0 z = z
  law : ∀ r t z, solve e pl a (r+t) z = solve e pl a r (solve e pl a t z)
  continuous : ∀ z, Continuous (fun t => solve e pl a t z)
  weak : ∀ x y f g, Weak s pl a x y f g ↔ ∀ t, solve e pl a t (x,y) = (f t,g t)
  conserved : ∀ z t, energy s L a (solve e pl a t z) = energy s L a z
  bulk : ∀ z t, let y := solve e pl a t z
    ‖y.2‖^2 + strainNorm (permeability Gyro.epsVac) γ (p/a^2) (q/a^2) ‖Bcore e pl (index a) y.1‖
      ‖Bmiddle e pl (index a) y.1‖ ‖Bwall e pl (index a) y.1‖ ‖divCore e pl y.1‖ ‖divMiddle e pl y.1‖ ≤
        energy s L a z
  surface : ∀ z t, let y := solve e pl a t z
    ‖innerHeight e L y.1‖^2 + ‖outerHeight e L y.1‖^2 ≤
      4*C*pulsePermeability/L * a^2 * (energy s L a z - ‖y.2‖^2)
  kinetic : ∀ z t, ‖(solve e pl a t z).2‖^2 ≤ energy s L a z
  increment : ∀ z t r,
    ‖embed s pl a (solve e pl a t z).1 - embed s pl a (solve e pl a r z).1‖ ≤
      √(energy s L a z) * |t-r|
  unique : ∀ x y, ∃! w : ℝ → s.V × Velocity v L,
    Weak s pl a x y (fun t => (w t).1) (fun t => (w t).2)


theorem stable (ha : 0 < a) (hr : 0 < ρ) (hs : 0 < σ) : Stable e pl a := by
  have h := Dilated.stable e pl (idx_pos ha)
  let t := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne') (α := Velocity v L)
  refine ⟨t.injective.comp h.injective,t.surjective.denseRange.comp h.dense t.continuous,
    graph pl,fun x => div_nonneg (h.nonnegative x) (sq_nonneg a),
    ⟨h.core.1,fun w => realize e pl ha hr.le hs.le (h.core.2 w)⟩,?_,?_,law e pl ha,?_,
    weak_iff e pl ha,fun z r => conservation e pl ha r z,bulk e pl ha,surface e pl ha,
    kinetic e pl ha,increment e pl ha,unique e pl ha⟩
  · intro f g P Q m
    obtain ⟨w,k⟩ := h.classical f g P Q m
    exact ⟨w,realize e pl ha hr.le hs.le k⟩
  · intro z
    rw [solve_apply,h.start,adjust_left ha]
  intro z
  exact (adjust a⁻¹).continuous.comp (h.continuous (adjust a z))

end Physical
end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
