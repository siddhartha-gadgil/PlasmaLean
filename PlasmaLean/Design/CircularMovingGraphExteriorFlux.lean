/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTransportLift
public import PlasmaLean.Design.CircularMovingGraphEulerian

/-! # Transport of the exterior normal flux by an ambient graph displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace



/-- A tangential component of the ambient velocity makes no contribution
to the first variation of exterior flux. -/
theorem graph_exterior_flux (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {V B : Space → Space} {g : Label}
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (cb : ContDiff ℝ 2 B)
    (eb : ∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (ev : ∀ q, ⟪V (i.toTestFace.map q),i.N q⟫ = g q)
    {φ : Space → ℝ} (cφ : ContDiff ℝ 2 φ) :
    (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl (fun y => cross (V y) (B y)) x,gradient φ x⟫) =
      SmoothBoundary.cell (along i.ω (i.fluxWeight*g) * (φ ∘ i.toTestFace.map)) := by
  let K := i.toTestFace.map
  let A := fun y => cross (V y) (B y)
  have ca : ContDiff ℝ 2 A := (crossBilinear.contDiff.comp cv).clm_apply cb
  have k : HasCompactSupport A := by
    refine kv.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    change crossBilinear (V x) _ = _
    rw [hx,map_zero]
    rfl
  have cg : ContDiff ℝ 2 g := by
    rw [← funext ev]
    exact (cv.comp i.ak.contDiff).inner ℝ i.normal_analytic.contDiff
  have same {d : Plane} (p : ∀ q, K (q+d) = K q) (q : Plane) : g (q+d) = g q := by
    rw [← ev,← ev,i.per _ p]
    exact congrArg (fun y => ⟪V y,i.N q⟫) (p q)
  have pg : SmoothBoundary.Periodic g :=
    ⟨fun a b => by simpa using same i.emb.periodicTorus.torusMap_add_θ (a,b),
     fun a b => by simpa using same i.emb.periodicTorus.torusMap_add_φ (a,b)⟩
  have triple (u t w n : Space) :
      ⟪cross (cross u t) w,n⟫ = ⟪t,n⟫ * ⟪w,u⟫ - ⟪u,n⟫ * ⟪w,t⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  let v := φ ∘ K
  have c₁ : ContDiff ℝ 1 v := (cφ.of_le (by norm_num)).comp i.ak.contDiff
  have pv : SmoothBoundary.Periodic v :=
    ⟨fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y)),
     fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))⟩
  obtain ⟨cw,wa,wu⟩ := i.weighted cg pg.first pg.second
  have av : Continuous (along i.ω v) :=
    (c₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e (q) : flux i (fun y => cross (A y) (gradient φ y)) q =
      -((i.fluxWeight*g) * along i.ω v) q := by
    have perp : ⟪i.Y (K q),i.N q⟫ = 0 := by
      unfold K
      rw [← i.vel]
      exact i.normal _ _
    have pull : ⟪gradient φ (K q),i.Y (K q)⟫ = i.speed q * along i.ω v q := by
      rw [inner_gradient_left,show i.Y (K q) = _ from (i.vel q).symm,map_smul,map_smul]
      unfold SmoothBoundary.along v
      rw [fderiv_comp q (cφ.differentiable (by norm_num) _) (show DifferentiableAt ℝ K q from (i.ak q trivial).differentiableAt)]
      rfl
    change i.area q * ⟪cross (cross (V (K q)) (B (K q))) (gradient φ (K q)),i.N q⟫ = _
    rw [triple,show B (K q) = _ from eb q,perp,show ⟪V (K q),i.N q⟫ = _ from ev q,pull]
    simp only [fluxWeight,Pi.mul_apply]
    ring
  change (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,gradient φ x⟫) = _
  rw [i.curl_pair out axis cp ca k cφ]
  simp_rw [e]
  rw [integral_neg,← cell_eq (cw.continuous.mul av),
    parts (cw.of_le (by norm_num)) ⟨wa,wu⟩ c₁ pv,neg_neg]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
