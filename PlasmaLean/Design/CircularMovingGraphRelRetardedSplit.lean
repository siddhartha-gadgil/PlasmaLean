/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitWeak
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffDual

/-! # Kinetic decomposition of a light-cone derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

/-- Extend the angular variable smoothly so that the Doppler denominator
stays positive everywhere and is unchanged on the unit sphere. -/
def direction (w : Space) := (2/(1+‖w‖^2):ℝ) • w

theorem direction_norm (w : Space) : ‖direction w‖ ≤ 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖w‖-1)]

theorem direction_smooth : ContDiff ℝ ∞ direction := by
  have d : ContDiff ℝ ∞ (fun x : Space => ‖x‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  exact (contDiff_const.div (contDiff_const.add d) (fun _ => by positivity)).smul contDiff_id

theorem ray_norm (w : Ray) : ‖(w:Space)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp w.property

theorem direction_ray (w : Ray) : direction w = w := by
  rw [direction,ray_norm,one_pow,one_add_one_eq_two,div_self two_ne_zero,one_smul]

theorem sublight {m : ℝ} (h : 0 < m) (p : Space) : ‖V m p‖ < 1 := by
  have e : 0 < Collision.H m p := by unfold Collision.H; positivity
  rw [Average.V,norm_smul,Real.norm_of_nonneg (inv_pos.mpr e).le,
    inv_mul_lt_iff₀ e,mul_one,Collision.H]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

theorem doppler {m : ℝ} (h : 0 < m) (w p : Space) :
    0 < 1 + ⟪V m p,direction w⟫ := by
  have l := (abs_real_inner_le_norm (V m p) (direction w)).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg _) (direction_norm w)).trans_lt (sublight h p))
  linarith [(abs_lt.mp l).1]

abbrev Symbol := Fin 6 → Space → Space → Space

def normal (m : Fin 6 → ℝ) (b : Symbol) (i : Fin 6) (w p : Space) :=
  ⟪b i w p,direction w⟫ / (1 + ⟪V (m i) p,direction w⟫)

def tangent (m : Fin 6 → ℝ) (b : Symbol) (i : Fin 6) (p w : Space) :=
  b i w p - normal m b i w p • (w + V (m i) p)

variable {m : Fin 6 → ℝ} {b : Symbol}

def Smooth (b : Symbol) := ∀ i, ContDiff ℝ 2 (Function.uncurry (b i))

theorem normal_smooth (pm : ∀ i, 0 < m i) (e : Smooth b) (i : Fin 6) :
    ContDiff ℝ 2 (Function.uncurry (normal m b i)) := by
  have d : ContDiff ℝ 2 direction := direction_smooth.of_le (by simp)
  have v : ContDiff ℝ 2 (V (m i)) := (V_smooth (pm i)).of_le (by simp)
  exact ((e i).inner ℝ (d.comp contDiff_fst)).div (contDiff_const.add
    ((v.comp contDiff_snd).inner ℝ (d.comp contDiff_fst)))
      (fun x => (doppler (pm i) x.1 x.2).ne')

theorem tangent_smooth (pm : ∀ i, 0 < m i) (e : Smooth b) (i : Fin 6) :
    ContDiff ℝ 2 (Function.uncurry (tangent m b i)) := by
  have v : ContDiff ℝ 2 (V (m i)) := (V_smooth (pm i)).of_le (by simp)
  have j : ContDiff ℝ 2 (Prod.swap : Space × Space → Space × Space) :=
    contDiff_snd.prodMk contDiff_fst
  exact ((e i).comp j).sub (((normal_smooth pm e i).comp j).smul
    (contDiff_snd.add (v.comp contDiff_fst)))

theorem orthogonal (pm : ∀ i, 0 < m i) (b : Symbol) (i : Fin 6) (p : Space) (w : Ray) :
    ⟪tangent m b i p w,(w:Space)⟫ = 0 := by
  have e := doppler (pm i) w p
  rw [direction_ray] at e
  rw [tangent,inner_sub_left,real_inner_smul_left,inner_add_left,
    real_inner_self_eq_norm_sq,ray_norm,one_pow,normal,direction_ray,div_mul_cancel₀ _ e.ne',
    sub_self]

theorem split (m : Fin 6 → ℝ) (b : Symbol) (i : Fin 6) (w p : Space)
    (f : Space →L[ℝ] ℝ) :
    f (b i w p) = normal m b i w p * f (w + V (m i) p) + f (tangent m b i p w) := by
  simp [tangent,mul_add]

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
