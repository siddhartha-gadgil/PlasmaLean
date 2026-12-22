/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrame

/-! # Analytic inverse of the wall frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem frame_inverse {U V : Plane → Plane} (au : AnalyticOnNhd ℝ U univ)
    (av : AnalyticOnNhd ℝ V univ) (det : ∀ z, InvariantGraph.area (U z) (V z) ≠ 0)
    (w : Plane) : ∃ a b : Label, AnalyticOnNhd ℝ a univ ∧ AnalyticOnNhd ℝ b univ ∧
      (∀ z, a z • U z + b z • V z = w) ∧
      ∀ z t, U z = U t → V z = V t → a z = a t ∧ b z = b t := by
  have an {A B : Plane → Plane} (a : AnalyticOnNhd ℝ A univ) (b : AnalyticOnNhd ℝ B univ) :
      AnalyticOnNhd ℝ (fun z => InvariantGraph.area (A z) (B z)) univ := by
    intro z hz
    exact ((analyticAt_fst.comp (a z hz)).mul (analyticAt_snd.comp (b z hz))).sub
      ((analyticAt_snd.comp (a z hz)).mul (analyticAt_fst.comp (b z hz)))
  have cw : AnalyticOnNhd ℝ (fun _ : Plane => w) univ := fun _ _ => analyticAt_const
  refine ⟨fun z => InvariantGraph.area w (V z) / InvariantGraph.area (U z) (V z),
    fun z => InvariantGraph.area (U z) w / InvariantGraph.area (U z) (V z),
    fun z hz => (an cw av z hz).div (an au av z hz) (det z),
    fun z hz => (an au cw z hz).div (an au av z hz) (det z),?_,?_⟩
  · intro z
    have h := det z
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      field_simp <;> unfold InvariantGraph.area <;> ring
  · intro z t u v
    simp only [u,v,and_self]

end PlasmaLean.Circular.Construction.Flow.Persist
