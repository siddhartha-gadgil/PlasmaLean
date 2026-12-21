/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThirdExpansion
public import PlasmaLean.Design.CircularCubicMap

/-!
# Polynomial cubic return coefficient

The third forcing is a quadratic family of operators applied to linear
directions. Interpolating four solutions therefore solves the variational
equation in every direction, and the orbit estimate identifies their
endpoint with the cubic coefficient of the actual return.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter Topology

private theorem apply_cubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Plane → E →L[ℝ] Plane} {D : Plane → E}
    (hq : Polar.Quad A) (hl : Polar.Lin D) : CubicMap (fun z => A z (D z)) := by
  let M := A (1,1) - A (1,0) - A (0,1)
  refine ⟨A (1,0) (D (1,0)), A (1,0) (D (0,1)) + M (D (1,0)),
    A (0,1) (D (1,0)) + M (D (0,1)), A (0,1) (D (0,1)), fun z => ?_⟩
  simp only [hq z,hl z,M,map_add,map_smul,add_apply,
    smul_apply,sub_apply]
  module

private theorem forcing_cubic (p : Poly) {W : Plane → ℝ → Plane}
    (qw : ∀ t, Polar.Quad (fun z => W z t)) (t : ℝ) :
    CubicMap (fun z => thirdForcing p W z t) := by
  let A := fderiv ℝ (fderiv ℝ (Function.uncurry (speed p)))
  have hq := (qw t).pair_zero
  have hl := (polar_displacement t).pair_zero
  have h1 := apply_cubic (hq.map (A (t,0))) hl
  have h2 := apply_cubic (hq.map (A (t,0)).flip) hl
  have h3 := apply_cubic (hl.diag (fderiv ℝ A (t,0))) hl
  exact ((h1.add h2).smul (1/2)).add (h3.smul (1/6))

private def interp (F : Plane → Plane) (z : Plane) :=
  (z.1^3-z.1*z.2^2) • F (1,0) + (z.2^3-z.1^2*z.2) • F (0,1) +
  ((z.1^2*z.2+z.1*z.2^2)/2) • F (1,1) + ((z.1*z.2^2-z.1^2*z.2)/2) • F (1,-1)

private theorem interp_cubic (F : Plane → Plane) : CubicMap (interp F) := by
  refine ⟨F (1,0),(1/2:ℝ) • (F (1,1)-F (1,-1)) - F (0,1),
    (1/2:ℝ) • (F (1,1)+F (1,-1)) - F (1,0),F (0,1),fun z => ?_⟩
  unfold interp
  module

private theorem interp_eq {F : Plane → Plane} (hf : CubicMap F) (z : Plane) :
    interp F z = F z := by
  obtain ⟨a,b,c,d,h⟩ := hf
  unfold interp
  rw [h,h (0,1),h (1,1),h (1,-1),h z]
  dsimp only
  module

private theorem interp_solution {A : ℝ × Plane →L[ℝ] Plane} {F : Plane → Plane}
    {V : Plane → ℝ → Plane} {t : ℝ}
    (h : ∀ z, HasDerivAt (V z) (A (0,V z t) + F z) t)
    (hf : CubicMap F) (z : Plane) :
    HasDerivAt (fun s => interp (fun w => V w s) z)
      (A (0,interp (fun w => V w t) z) + F z) t := by
  let a := z.1^3-z.1*z.2^2
  let b := z.2^3-z.1^2*z.2
  let c := (z.1^2*z.2+z.1*z.2^2)/2
  let d := (z.1*z.2^2-z.1^2*z.2)/2
  have he : ((0:ℝ),interp (fun w => V w t) z) =
      a • ((0:ℝ),V (1,0) t) + b • ((0:ℝ),V (0,1) t) +
      c • ((0:ℝ),V (1,1) t) + d • ((0:ℝ),V (1,-1) t) := by
    exact Prod.ext (by simp) rfl
  rw [he,← interp_eq hf z]
  simp only [map_add,map_smul]
  convert ((((h (1,0)).const_smul a).add ((h (0,1)).const_smul b)).add
    ((h (1,1)).const_smul c)).add ((h (1,-1)).const_smul d) using 1
  · rfl
  simp only [interp,a,b,c,d,smul_add]
  abel

/-- Polynomial variational solutions, jointly continuous in direction and time. -/
theorem cubic_solution {p : Poly} (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W V : Plane → ℝ → Plane,
      (∀ z, W z 0 = 0 ∧ ∀ t, HasDerivAt (W z)
        (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W z t) + forcing p z.1 z.2 t) t) ∧
      (∀ z, V z 0 = 0 ∧ ∀ t, HasDerivAt (V z)
        (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,V z t) + thirdForcing p W z t) t) ∧
      (∀ t, QuadraticMap (fun z => W z t)) ∧ (∀ t, CubicMap (fun z => V z t)) ∧
      Continuous (Function.uncurry W) ∧ Continuous (Function.uncurry V) := by
  obtain ⟨W,V,hw,qw,_,hv,_⟩ := third_solution hh hp
  let U := fun z t => interp (fun w => V w t) z
  have hu (z : Plane) : U z 0 = 0 ∧ ∀ t, HasDerivAt (U z)
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,U z t) + thirdForcing p W z t) t := by
    refine ⟨by simp [U,interp,fun w => (hv w).1],fun t => ?_⟩
    exact interp_solution (A := fderiv ℝ (Function.uncurry (speed p)) (t,0))
      (V := V) (fun w => (hv w).2 t) (forcing_cubic p qw t) z
  refine ⟨W,U,hw,hu,?_,fun t => interp_cubic (fun w => V w t),?_,?_⟩
  · intro t z
    dsimp only
    rw [show W z t = _ from qw t z]
    module
  · have cw (z : Plane) : Continuous (W z) :=
      continuous_iff_continuousAt.mpr fun t => ((hw z).2 t).continuousAt
    have h : Function.uncurry W = fun a : Plane × ℝ =>
        (a.1.1^2-a.1.1*a.1.2) • W (1,0) a.2 + (a.1.2^2-a.1.1*a.1.2) • W (0,1) a.2 +
        (a.1.1*a.1.2) • W (1,1) a.2 := funext fun a => qw a.2 a.1
    rw [h]
    fun_prop
  · have cv (z : Plane) : Continuous (V z) :=
      continuous_iff_continuousAt.mpr fun t => ((hv z).2 t).continuousAt
    simp only [U,interp]
    fun_prop

/-- Every fitting harmonic potential has a homogeneous polynomial cubic
coefficient in the directional expansion of its one-turn map. -/
theorem cubic_expansion {p : Poly} (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ W V : Plane → Plane, QuadraticMap W ∧ CubicMap V ∧ ∀ z : Plane,
      Tendsto (fun e => (e^3)⁻¹ • (g.turn z e - e • monodromy z - e^2 • W z))
        (𝓝[≠] 0) (𝓝 (V z)) := by
  obtain ⟨W,V,hw,hv,qw,cv,_,_⟩ := cubic_solution hh hp
  exact ⟨fun z => W z (2*π),fun z => V z (2*π),qw _,cv _,g.third_expansion_with hh hp hw hv⟩

end PlasmaLean.Circular.Construction.Flow
