/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistFlux

/-! # Transport of the section density along angular trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Vacuum PolynomialField Real Harmonic Axis Filter Topology

/-- The cylindrical section returns to its original density after one turn. -/
theorem density_period (B : Space → Space) (x y : ℝ) : density B (2*π) x y = density B 0 x y := by
  simp [density,angular,position,circle]

private theorem transport_identity {V : Set Space} {B : Space → Space} (vac : VacuumField V B) (t x y : ℝ)
    (mem : point (t,x,y) ∈ V) (hd : 0 < density B t x y)
    (hs : ContDiffAt ℝ 1 (Function.uncurry (speedOf B)) (t,x,y)) :
    let D := fderiv ℝ (fun w : ℝ × Plane => density B w.1 w.2.1 w.2.2) (t,x,y)
    let A := fderiv ℝ (Function.uncurry (speedOf B)) (t,x,y)
    D (1,speedOf B t (x,y)) = -density B t x y * ((A (0,1,0)).1 + (A (0,0,1)).2) := by
  let ρ := fun w : ℝ × Plane => density B w.1 w.2.1 w.2.2
  let D := fderiv ℝ ρ (t,x,y)
  let A := fderiv ℝ (Function.uncurry (speedOf B)) (t,x,y)
  let V := speedOf B t (x,y)
  have dρ : HasFDerivAt ρ D (t,x,y) :=
    ((flux_smooth vac t x y mem).1.differentiableAt one_ne_zero).hasFDerivAt
  have ds : HasFDerivAt (Function.uncurry (speedOf B)) A (t,x,y) :=
    (hs.differentiableAt one_ne_zero).hasFDerivAt
  have T : HasDerivAt (fun r => (r,x,y)) (1,0,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (x,y))
  have X : HasDerivAt (fun r => (t,r,y)) (0,1,0) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have Y : HasDerivAt (fun r => (t,x,r)) (0,0,1) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have ht' := dρ.comp_hasDerivAt t T
  have ht : HasDerivAt (fun s => density B s x y) (D (1,0,0)) t := ht'
  have hX : HasDerivAt (fun r => fluxX B t r y)
      (D (0,1,0)*V.1 + density B t x y * (A (0,1,0)).1) x := by
    have hdX := dρ.comp_hasDerivAt x X
    have sx := ds.comp_hasDerivAt x X
    have px := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x sx
    apply (hdX.fun_mul px).congr_of_eventuallyEq
    filter_upwards [hdX.continuousAt.eventually (lt_mem_nhds hd)] with r hr
    exact (mul_div_cancel₀ (fluxX B t r y) (show density B t r y ≠ 0 from ne_of_gt hr)).symm
  have hY : HasDerivAt (fun r => fluxY B t x r)
      (D (0,0,1)*V.2 + density B t x y * (A (0,0,1)).2) y := by
    have hdY := dρ.comp_hasDerivAt y Y
    have sy := ds.comp_hasDerivAt y Y
    have py := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y sy
    apply (hdY.fun_mul py).congr_of_eventuallyEq
    filter_upwards [hdY.continuousAt.eventually (lt_mem_nhds hd)] with r hr
    exact (mul_div_cancel₀ (fluxY B t x r) (show density B t x r ≠ 0 from ne_of_gt hr)).symm
  have h := continuity_equation vac t x y mem
  rw [ht.deriv,hX.deriv,hY.deriv] at h
  have hv : ((1:ℝ),V) = ((1:ℝ),(0:ℝ),(0:ℝ)) + V.1 • ((0:ℝ),(1:ℝ),(0:ℝ)) +
      V.2 • ((0:ℝ),(0:ℝ),(1:ℝ)) := by ext <;> simp
  change D (1,V) = -density B t x y * ((A (0,1,0)).1 + (A (0,0,1)).2)
  rw [hv,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linear_combination h

/-- Along a field line the logarithmic rate of flux density is the
negative trace of the transverse speed derivative. -/
theorem density_deriv {V : Set Space} {B : Space → Space} (vac : VacuumField V B) {u : ℝ → Plane} {t : ℝ}
    (hu : HasDerivAt u (speedOf B t (u t)) t) (mem : point (t,u t) ∈ V)
    (hd : 0 < angular t (B (point (t,u t)))) :
    let d := fun s => angular s (B (point (s,u s)))
    let A := fderiv ℝ (Function.uncurry (speedOf B)) (t,u t)
    HasDerivAt d (-(d t)*((A (0,1,0)).1+(A (0,0,1)).2)) t := by
  have hs := speed_smooth (B := B) (p := (t,u t))
    ((vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds mem)).of_le (by norm_num)) hd
  have h := ((flux_smooth vac t _ (u t).2 mem).1.differentiableAt one_ne_zero).hasFDerivAt
  have hc := h.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hu)
  change HasDerivAt _ (-(density B t (u t).1 (u t).2)*_) t
  rw [← transport_identity vac t _ _ mem hd hs]
  exact hc

end PlasmaLean.Circular.Construction.Flow.Persist
