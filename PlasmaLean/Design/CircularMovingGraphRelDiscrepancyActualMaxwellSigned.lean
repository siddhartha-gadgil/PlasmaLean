/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellStationary

/-! # The two signed components of the weak Maxwell integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

open Vacuum
abbrev Reader := MaxwellGroup.Fiber →L[ℝ] Space
abbrev Put := Space →L[ℝ] MaxwellGroup.Fiber

structure Signed (P : Put) (X Y : Reader) : Prop where
  read : ∀ u y, (inner ℂ u (P y)).re = ⟪X u,y⟫
  curl : ∀ u (A : Space → Space) x, DifferentiableAt ℝ A x →
    (inner ℂ u (curlFull (P ∘ A) x)).re = -⟪Y u,fieldCurl A x⟫

theorem electric_sign : Signed injection readE readB := by
  refine ⟨pair_inj,fun u A x h => ?_⟩
  rw [curl_inj x h,inner_neg_right,Complex.neg_re,pair_readB]

theorem magnetic_sign : Signed MaxwellGroup.magnetic readB (-readE) := by
  refine ⟨pair_readB,fun u A x h => ?_⟩
  rw [curl_mag x h,pair_inj]
  change _ = -⟪-readE u,fieldCurl A x⟫
  rw [inner_neg_left,neg_neg]

variable {P : Put} {X Y : Reader} {A : ℝ × Space → Space} {t : ℝ}
    {g : ℝ → MaxwellGroup.State}

def action (A : ℝ × Space → Space) (t : ℝ) (x E B J : Space) : ℝ :=
  ⟪E,dt A (t,x)⟫ + ⟪B,fieldCurl (fun y => A (t,y)) x⟫ - ⟪J,A (t,x)⟫

theorem Signed.point_eq (h : Signed P X Y) (c : ContDiff ℝ 1 A)
    (s : ℝ) (x : Space) (u j : MaxwellGroup.Fiber) :
    point (P ∘ A) s x u j = action A s x (X u) (Y u) (-X j) := by
  have d : dt (P ∘ A) (s,x) = P (dt A (s,x)) := by
    rw [dt,dt,fderiv_comp _ P.differentiableAt (c.differentiable one_ne_zero _),P.fderiv]
    rfl
  have r : rot (P ∘ A) (s,x) = curlFull (P ∘ (fun y => A (s,y))) x := rfl
  rw [point,d,r,inner_sub_right,Complex.add_re,Complex.sub_re,h.read,
    h.curl u (fun y => A (s,y)) x ((c.comp₂ (contDiff_const (c:=s)) contDiff_id).differentiable one_ne_zero x),
    Function.comp_apply,h.read,action,inner_neg_left,sub_neg_eq_add,sub_neg_eq_add]

theorem Signed.integral (h : Signed P X Y) (p : 0 ≤ t) (u : MaxwellGroup.State)
    (i : IntegrableOn g (Ioc 0 t)) (c : ContDiff ℝ 1 A) (k : HasCompactSupport A) :
    (∫ x, ⟪X (forced u g t x),A (t,x)⟫) - (∫ x, ⟪X (u x),A (0,x)⟫) =
      ∫ s in Ioc 0 t, ∫ x, action A s x (X (forced u g s x)) (Y (forced u g s x))
        (-X (g s x)) := by
  have e := spatial p u i (P.contDiff.comp c) (k.comp_left (map_zero P))
  simp only [h.point_eq c,Function.comp_apply,h.read] at e
  exact e

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
