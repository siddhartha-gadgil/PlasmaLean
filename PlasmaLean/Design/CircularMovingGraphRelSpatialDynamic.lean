/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDynamicWeak

/-! # Global linear fixed-wall stability at every physical scale -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    {u : WallData v H pulsePermeability p q b i o U V D W Ψ C}
    {ρ σ γ : ℝ} {s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1}
    (e : Evolution u s) {L ε : ℝ} (pl : 0 < L)

include e in
/-- A single global weak solution for each arbitrary finite-form displacement
and square-integrable velocity. -/
theorem unique_weak (x : s.V) (y : Velocity v L) :
    ∃! w : ℝ → s.V × Velocity v L, Weak s pl x y (fun t => (w t).1) (fun t => (w t).2) := by
  refine ⟨fun t => orbit e pl t (x,y),(weak_iff e pl _ _ _ _).mpr (fun _ => rfl),?_⟩
  intro w h
  exact funext fun t => ((weak_iff e pl _ _ _ _).mp h t).symm

theorem conjugation (t : ℝ) (z : s.V × Dilation.KineticSpace v) :
    orbit e pl (L*t) (z.1,velocity pl v z.2) =
      ((e.flow.run t z).1,velocity pl v (e.flow.run t z).2) := by
  rw [orbit,run_apply,inv_mul_cancel_left₀ pl.ne']
  simp only [ContinuousLinearEquiv.symm_apply_apply,Prod.mk.eta]

/-- Stability of the physical linearized fixed-wall problem. The coordinates
on the displacement domain are independent of scale. `graph_norm` and `core`
identify its physical norm and a dense set of physical motions.
The two energy inequalities hold in physical units. -/
structure Stable (ε : ℝ) : Prop where
  injective : Function.Injective (displacement s pl)
  dense : DenseRange (displacement s pl)
  graph_norm : ∀ x, potential s L x + (L^2)⁻¹ * ‖displacement s pl x‖^2 = L^3 * ‖x‖^2
  nonnegative : ∀ x, 0 ≤ potential s L x
  core : DenseRange s.i ∧ ∀ a, Represents e pl ε (s.i a) (L • first a) (L • last a)
    (Dilation.stretch L (X a)) (Dilation.stretch L (Y a))
  classical : ∀ f g P Q, Dilation.ScaledMotion L i o Ψ f g P Q →
    ∃ a, Represents e pl ε (s.i a) f g P Q
  time : ∀ t z, orbit e pl (L*t) (z.1,velocity pl v z.2) =
    ((e.flow.run t z).1,velocity pl v (e.flow.run t z).2)
  start : ∀ z, orbit e pl 0 z = z
  law : ∀ r t z, orbit e pl (r+t) z = orbit e pl r (orbit e pl t z)
  continuous : ∀ z, Continuous (fun t => orbit e pl t z)
  weak : ∀ x y f g, Weak s pl x y f g ↔ ∀ t, orbit e pl t (x,y) = (f t,g t)
  conserved : ∀ z t, total s L (orbit e pl t z) = total s L z
  bulk : ∀ z t, let a := orbit e pl t z
    ‖a.2‖^2 + strainNorm (permeability ε) γ p q ‖Bcore e pl ε a.1‖
      ‖Bmiddle e pl ε a.1‖ ‖Bwall e pl ε a.1‖ ‖divCore e pl a.1‖ ‖divMiddle e pl a.1‖ ≤
        total s L z
  surface : ∀ z t, let a := orbit e pl t z
    ‖innerHeight e L a.1‖^2 + ‖outerHeight e L a.1‖^2 ≤
      4*C*pulsePermeability/L * (total s L z - ‖a.2‖^2)
  kinetic : ∀ z t, ‖(orbit e pl t z).2‖^2 ≤ total s L z
  increment : ∀ z t r,
    ‖displacement s pl (orbit e pl t z).1 - displacement s pl (orbit e pl r z).1‖ ≤
      √(total s L z) * |t-r|
  isometric : Isometric s pl e.flow

theorem stable (he : 0 < ε) : Stable e pl ε := by
  obtain ⟨inj,den⟩ := embedding e pl
  exact ⟨inj,den,graph pl,potential_nonneg pl,⟨s.dense,represents_stretch e pl he⟩,
    fun _ _ _ _ m => represents e pl he m,conjugation e pl,
    start _ _ _ _,law _ _ _ _,continuous _ _ _ _,weak_iff e pl,conservation e pl,
    bulk e pl he,surface e pl,speed e pl,increment e pl,isometric e pl⟩

/-- A single reference evolution supplies every physical scale. This is the
unforced linearized ideal system for the equilibrium and fixed wall.
No time-dependent kinetic backreaction or moving wall is assumed. -/
theorem scaled (u : WallData v H pulsePermeability p q b i o U V D W Ψ C)
    (pp : 0 < p) (pq : 0 < q) (γ ρ σ : ℝ) (pg : 0 < γ) (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1, ∃ e : Evolution u s,
      ∀ {L : ℝ} (pl : 0 < L) {ε : ℝ}, 0 < ε → Stable e pl ε := by
  obtain ⟨s,⟨e⟩⟩ := dynamic u pulsePermeability_pos pp pq γ ρ σ pg hr hs
  exact ⟨s,e,fun {_} pl {_} he => stable e pl he⟩

end Dilated
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
