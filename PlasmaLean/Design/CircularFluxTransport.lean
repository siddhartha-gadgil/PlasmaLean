/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFlux

/-! # Transport of the section density along angular trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Harmonic Axis Filter Topology

/-- The cylindrical section returns to its original density after one turn. -/
theorem density_period (p : Poly) (x y : ℝ) : density p (2*π) x y = density p 0 x y := by
  simp [density,angular,position,circle]

private theorem transport_identity {p : Poly} (hh : IsHarmonic p) (t x y : ℝ)
    (hx : 0 < 1+x) (hd : 0 < density p t x y)
    (hs : ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,x,y)) :
    let D := fderiv ℝ (fun w : ℝ × Plane => density p w.1 w.2.1 w.2.2) (t,x,y)
    let A := fderiv ℝ (Function.uncurry (speed p)) (t,x,y)
    D (1,speed p t (x,y)) = -density p t x y * ((A (0,1,0)).1 + (A (0,0,1)).2) := by
  let ρ := fun w : ℝ × Plane => density p w.1 w.2.1 w.2.2
  let D := fderiv ℝ ρ (t,x,y)
  let A := fderiv ℝ (Function.uncurry (speed p)) (t,x,y)
  let V := speed p t (x,y)
  have dρ : HasFDerivAt ρ D (t,x,y) :=
    ((flux_smooth hh t x y hx).1.differentiableAt one_ne_zero).hasFDerivAt
  have ds : HasFDerivAt (Function.uncurry (speed p)) A (t,x,y) :=
    (hs.differentiableAt one_ne_zero).hasFDerivAt
  have T : HasDerivAt (fun r => (r,x,y)) (1,0,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (x,y))
  have X : HasDerivAt (fun r => (t,r,y)) (0,1,0) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have Y : HasDerivAt (fun r => (t,x,r)) (0,0,1) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have ht' := dρ.comp_hasDerivAt t T
  have ht : HasDerivAt (fun s => density p s x y) (D (1,0,0)) t := ht'
  have hX : HasDerivAt (fun r => fluxX p t r y)
      (D (0,1,0)*V.1 + density p t x y * (A (0,1,0)).1) x := by
    have hdX := dρ.comp_hasDerivAt x X
    have sx := ds.comp_hasDerivAt x X
    have px := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x sx
    apply (hdX.fun_mul px).congr_of_eventuallyEq
    filter_upwards [hdX.continuousAt.eventually (lt_mem_nhds hd)] with r hr
    exact (mul_div_cancel₀ (fluxX p t r y) (show density p t r y ≠ 0 from ne_of_gt hr)).symm
  have hY : HasDerivAt (fun r => fluxY p t x r)
      (D (0,0,1)*V.2 + density p t x y * (A (0,0,1)).2) y := by
    have hdY := dρ.comp_hasDerivAt y Y
    have sy := ds.comp_hasDerivAt y Y
    have py := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y sy
    apply (hdY.fun_mul py).congr_of_eventuallyEq
    filter_upwards [hdY.continuousAt.eventually (lt_mem_nhds hd)] with r hr
    exact (mul_div_cancel₀ (fluxY p t x r) (show density p t x r ≠ 0 from ne_of_gt hr)).symm
  have h := continuity_equation hh t x y hx
  rw [ht.deriv,hX.deriv,hY.deriv] at h
  have hv : ((1:ℝ),V) = ((1:ℝ),(0:ℝ),(0:ℝ)) + V.1 • ((0:ℝ),(1:ℝ),(0:ℝ)) +
      V.2 • ((0:ℝ),(0:ℝ),(1:ℝ)) := by ext <;> simp
  change D (1,V) = -density p t x y * ((A (0,1,0)).1 + (A (0,0,1)).2)
  rw [hv,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linear_combination h

/-- Along a field line the logarithmic rate of flux density is the
negative trace of the transverse speed derivative. -/
theorem density_deriv {p : Poly} (hh : IsHarmonic p) {u : ℝ → Plane} {t : ℝ}
    (hu : HasDerivAt u (speed p t (u t)) t) (hx : 0 < 1+(u t).1)
    (hd : 0 < density p t (u t).1 (u t).2)
    (hs : ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,u t)) :
    let d := fun s => density p s (u s).1 (u s).2
    let A := fderiv ℝ (Function.uncurry (speed p)) (t,u t)
    HasDerivAt d (-(d t)*((A (0,1,0)).1+(A (0,0,1)).2)) t := by
  have h := ((flux_smooth hh t _ (u t).2 hx).1.differentiableAt one_ne_zero).hasFDerivAt
  have hc := h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hu)
  dsimp only
  rw [← transport_identity hh t _ _ hx hd hs]
  exact hc

end PlasmaLean.Circular.Construction.Flow
