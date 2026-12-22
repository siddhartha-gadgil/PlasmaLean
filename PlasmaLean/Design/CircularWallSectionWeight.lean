/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSectionLift
public import PlasmaLean.Design.CircularWallLocalReturn

/-! # Return in a periodic magnetic section chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist

def sectionWeight (C : Plane → Plane) (B : Space → Space) (k : ℝ) (x : Plane) :=
  k*(fluxWeight B (C x)*(fderiv ℝ C x).det)

theorem section_weight_law {B : Space → Space} {V : Set Space} {C G : Plane → Plane}
    (vac : VacuumField V B) (ac : AnalyticOnNhd ℝ C univ) {x : Plane}
    (tr : Travels V B (2*π) (C x)) (ag : AnalyticAt ℝ G x)
    (eq : ∀ᶠ y in 𝓝 x, C (G y) = back B (2*π) (C y)) (k : ℝ) :
    sectionWeight C B k (G x) * (fderiv ℝ G x).det = sectionWeight C B k x := by
  obtain ⟨af,law⟩ := weighted_return vac tr
  have e : C ∘ G =ᶠ[𝓝 x] back B (2*π) ∘ C := eq
  have j := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (ac _ trivial).differentiableAt ag.differentiableAt,
    fderiv_comp x af.differentiableAt (ac _ trivial).differentiableAt] at j
  have m (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det*M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have det := congrArg ContinuousLinearMap.det j
  rw [m,m] at det
  unfold sectionWeight
  rw [eq.self_of_nhds,mul_assoc,mul_assoc,det,← mul_assoc _ _ (fderiv ℝ C x).det,law]

theorem periodic_band {Q : Plane → Prop} (per : Function.Periodic Q ((2*π,0):Plane))
    (loc : ∀ t : ℝ, ∀ᶠ x in 𝓝 ((t,0):Plane), Q x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ flatBand r, Q x := by
  obtain ⟨r,p,ok⟩ := uniform_section (fun t u => Q (t,u))
    (fun t u => by simpa using (per (t,u)).to_iff) loc
  exact ⟨r,p,fun x hx => ok x.1 x.2 (by simpa [flatBand,band] using hx)⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
