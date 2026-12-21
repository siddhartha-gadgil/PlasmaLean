/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularRegularity
public import PlasmaLean.Theory.Circular.Polar

/-! # Polarization of the linear and second-order circular orbits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis

variable {p : Poly}

private theorem combine {A : ℝ × Plane →L[ℝ] Plane} {U V W : ℝ → Plane}
    {u v w : Plane} {t : ℝ}
    (hU : HasDerivAt U (A (0,U t) + u) t)
    (hV : HasDerivAt V (A (0,V t) + v) t)
    (hW : HasDerivAt W (A (0,W t) + w) t)
    (a b c : ℝ) :
    HasDerivAt (fun s => a • U s + b • V s + c • W s)
      (A (0,a • U t + b • V t + c • W t) + (a • u + b • v + c • w)) t := by
  have he : ((0:ℝ),a • U t + b • V t + c • W t) =
      a • ((0:ℝ),U t) + b • ((0:ℝ),V t) + c • ((0:ℝ),W t) := by simp
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  convert ((hU.const_smul a).add (hV.const_smul b)).add (hW.const_smul c) using 1
  simp only [smul_add]
  abel

theorem polar_displacement (t : ℝ) :
    Polar.Lin (fun z : Plane => displacement z.1 z.2 t) := by
  intro z
  ext <;> simp [displacement,Linear.R,Linear.Z,X,Y,Rotation.u,Rotation.v] <;> ring

private theorem polar_forcing (p : Poly) (t : ℝ) :
    Polar.Quad (fun z : Plane => forcing p z.1 z.2 t) := by
  exact ((polar_displacement t).pair_zero.diag
    (fderiv ℝ (fderiv ℝ (Function.uncurry (speed p))) (t,0))).smul (1/2)

/-- The three launches along the coordinate axes and their sum generate a
single family solving the second variational equation in all directions. -/
theorem polar_orbit (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W : Plane → ℝ → Plane, (∀ z, W z 0 = 0 ∧ ∀ t, HasDerivAt (W z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W z t) + forcing p z.1 z.2 t) t) ∧
      ∀ t, Polar.Quad (fun z => W z t) := by
  obtain ⟨U,u0,hu⟩ := second_solution hh hp 1 0
  obtain ⟨V,v0,hv⟩ := second_solution hh hp 0 1
  obtain ⟨W,w0,hw⟩ := second_solution hh hp 1 1
  let Q := fun (z : Plane) (t : ℝ) =>
    (z.1^2-z.1*z.2) • U t + (z.2^2-z.1*z.2) • V t + (z.1*z.2) • W t
  refine ⟨Q,?_,?_⟩
  · intro z
    refine ⟨by simp [Q,u0,v0,w0],?_⟩
    intro t
    rw [show forcing p z.1 z.2 t = _ from polar_forcing p t z]
    exact combine (hu t) (hv t) (hw t) _ _ _
  · intro t z
    simp [Q]

end PlasmaLean.Circular.Construction.Flow
