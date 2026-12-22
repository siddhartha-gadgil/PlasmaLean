/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInverseBand
public import PlasmaLean.Design.CircularWallDensityChart

/-! # The determinant of the return in area coordinates -/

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

theorem chart_det {C D F : Plane → Plane} {y : Plane} {ρ : Plane → ℝ}
    (a : DifferentiableAt ℝ C (D y)) (b : DifferentiableAt ℝ C (F (D y)))
    (f : DifferentiableAt ℝ F (D y)) (d : DifferentiableAt ℝ D y)
    (e : ∀ᶠ t in 𝓝 y, C (D t) = t)
    (u : (fderiv ℝ C (D y)).det = ρ (D y))
    (v : (fderiv ℝ C (F (D y))).det = ρ (F (D y)))
    (law : ρ (F (D y)) * (fderiv ℝ F (D y)).det = ρ (D y)) :
    (fderiv ℝ (C ∘ F ∘ D) y).det = 1 := by
  have m (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det*M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  have eq : C ∘ D =ᶠ[𝓝 y] id := e
  have j := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y a d,fderiv_id] at j
  rw [fderiv_comp y b (f.comp y d),fderiv_comp y f d,m,m,Function.comp_apply,v,← mul_assoc,law,← u,← m,j]
  exact LinearMap.det_id

theorem flat_mono {r s : ℝ} (le : s ≤ r) : flatBand s ⊆ flatBand r :=
  fun _ h => lt_of_lt_of_le h le

theorem safe_flat {F : Plane → Plane} {s r : ℝ}
    (ps : 0 < s) (pr : 0 < r) (df : degree F)
    (af : AnalyticOnNhd ℝ F (flatBand s)) (fix : ∀ t, (F (t,0)).2 = 0) :
    ∃ v : ℝ, 0 < v ∧ v ≤ s ∧ MapsTo F (flatBand v) (flatBand r) := by
  obtain ⟨v,pv,le,safe⟩ := safe_band (f := fun _ => 0) continuous_const (fun _ => rfl)
    (lt_min ps pr) df (af.continuousOn.mono (flat_mono (min_le_left _ _))) fix
  exact ⟨v,pv,le.trans (min_le_left _ _),safe.mono_right (flat_mono (min_le_right _ _))⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
