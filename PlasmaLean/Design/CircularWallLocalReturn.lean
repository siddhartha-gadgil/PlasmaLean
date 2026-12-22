/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallWeightedAccumulation

/-! # Local vacuum returns and preservation of the cylindrical flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology

theorem travels_near {V : Set Space} {B : Space → Space} {T : ℝ} {z : Plane}
    (pt : 0 ≤ T) (vac : VacuumField V B) (tr : Travels V B T z) :
    ∀ᶠ y in 𝓝 z, Travels V B T y := by
  obtain ⟨y,y0,_,track⟩ := tr
  have path : Path B T z y :=
    ⟨y0,fun t ht => ⟨(track t ht).1,
      (speed_analytic vac (track t ht).2.1 (track t ht).2.2).contDiffAt⟩⟩
  have m (t) (ht : t ∈ Icc (-T) T) := (track t ht).2.1
  have c {E : Type} [MetricSpace E] (f : Space → E) :
      TendstoUniformlyOn (fun _ : Plane => f) f (𝓝 z) V :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
      Eventually.of_forall fun _ _ _ => by simpa using pe
  have h := joint pt path vac vac.isOpen m m (fun t ht => (track t ht).2.2)
    (Eventually.of_forall fun _ => vac) (c B) (c (fderiv ℝ B)) (tendsto_id (α := Plane))
  exact h.1.mono fun _ e => e.1

theorem local_return {V : Set Space} {B : Space → Space} {z : Plane}
    (vac : VacuumField V B) (tr : Travels V B (2*π) z) :
    (∀ᶠ y in 𝓝 z, Travels V B (2*π) y) ∧ AnalyticAt ℝ (back B (2*π)) z ∧
      density B 0 (back B (2*π) z).1 (back B (2*π) z).2 * (fderiv ℝ (back B (2*π)) z).det =
        density B 0 z.1 z.2 :=
  ⟨travels_near two_pi_pos.le vac tr,weighted_return vac tr⟩

end PlasmaLean.Circular.Construction.Flow.Persist
