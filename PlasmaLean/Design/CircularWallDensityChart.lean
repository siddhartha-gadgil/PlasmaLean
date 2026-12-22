/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnalyticAccumulation

/-! # Canonical action coordinates for a positive density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries



open Persist

def densityChart (ρ : Plane → ℝ) (q : Plane) : Plane :=
  (q.1, Persist.primitive ρ (fun _ => 0) q)

variable {ρ : Plane → ℝ} {r : ℝ}

theorem densityChart_degree (per : Function.Periodic ρ ((2*π,0) : Plane)) :
    degree (densityChart ρ) := by
  intro q
  have e (v : ℝ) : ρ (q.1+2*π,v) = ρ (q.1,v) := by simpa using per (q.1,v)
  simp [densityChart,Persist.primitive,e,Prod.mk_add_mk]

theorem densityChart_zero (ρ : Plane → ℝ) (t : ℝ) : densityChart ρ (t,0) = (t,0) := by
  simp [densityChart,Persist.primitive]

theorem densityChart_inj (a : AnalyticOnNhd ℝ ρ (band (fun _ => 0) r))
    (pos : ∀ x ∈ band (fun _ => 0) r, 0 < ρ x) :
    InjOn (densityChart ρ) (band (fun _ => 0) r) := by
  rintro ⟨x,u⟩ hu ⟨y,v⟩ hv e
  have eq : x = y := congrArg Prod.fst e
  subst y
  exact Prod.ext rfl (action_equal a pos hu hv (congrArg Prod.snd e))

theorem densityChart_det (a : AnalyticOnNhd ℝ ρ (band (fun _ => 0) r)) {x : Plane}
    (hx : x ∈ band (fun _ => 0) r) :
    (fderiv ℝ (densityChart ρ) x).det = ρ x := by
  obtain ⟨c,d⟩ := primitive_regular (fun _ _ => analyticAt_const) a hx
  have e := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).prodMk
    (c.differentiableAt one_ne_zero).hasFDerivAt
  unfold densityChart
  rw [e.fderiv,plane_det_formula]
  simp [ContinuousLinearMap.prod_apply,d]

theorem densityChart_pos (a : AnalyticOnNhd ℝ ρ (band (fun _ => 0) r))
    (pos : ∀ x ∈ band (fun _ => 0) r, 0 < ρ x) {x : Plane}
    (hx : x ∈ band (fun _ => 0) r) :
    0 < (densityChart ρ x).2 ↔ 0 < x.2 := by
  let G := fun t => (densityChart ρ (x.1,t)).2
  have d (t : ℝ) (ht : t ∈ Ioo (-r) r) : HasDerivAt G (ρ (x.1,t)) t := by
    have m : (x.1,t) ∈ band (fun _ => 0) r := by simpa [band,abs_lt] using ht
    obtain ⟨c,dc⟩ := primitive_regular (fun _ _ => analyticAt_const) a m
    have dt := ((c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x.1).prodMk (hasDerivAt_id' t)))
    rw [dc] at dt
    exact dt
  have mono : StrictMonoOn G (Ioo (-r) r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [(d t (interior_subset ht)).deriv]
    exact pos (x.1,t) (by simpa [band,abs_lt] using (interior_subset ht : t ∈ Ioo (-r) r))
  have m : x.2 ∈ Ioo (-r) r := by simpa [band,abs_lt] using hx
  have z : (0:ℝ) ∈ Ioo (-r) r := by constructor <;> linarith [m.1,m.2]
  have e : G 0 = 0 := by simp [G,densityChart_zero]
  simpa only [e] using mono.lt_iff_lt z m

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
