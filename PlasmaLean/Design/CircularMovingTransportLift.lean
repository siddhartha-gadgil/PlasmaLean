/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCurlPair
public import PlasmaLean.Design.CircularMovingVectorTrace

/-! # Lifting the differentiated pressure weight to the exterior -/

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



private theorem curl_triple (n t v : Space) (one : ‖n‖ = 1) (perp : ⟪t,n⟫ = 0) :
    ⟪cross (cross n t) v,n⟫ = -⟪v,t⟫ := by
  have h : ⟪cross (cross n t) v,n⟫ = ⟪t,n⟫ * ⟪v,n⟫ - ⟪n,n⟫ * ⟪v,t⟫ := by
    rw [PiLp.inner_apply n n]
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [h,perp,real_inner_self_eq_norm_sq,one]
  ring

theorem transport_lift (i : CurvedFace) (out : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g) :
    ∃ A : Space → Space, ContDiff ℝ 2 A ∧ HasCompactSupport A ∧
      ∀ φ : Space → ℝ, ContDiff ℝ 2 φ →
      (∫ x in (core i.R i.z)ᶜ, ⟪fieldCurl A x,gradient φ x⟫) =
        SmoothBoundary.cell (along i.ω (i.fluxWeight*g) * (φ ∘ i.toTestFace.map)) := by
  let K := i.toTestFace.map
  let u := fun q => g q • cross (i.N q) (i.Y (K q))
  have cy : ContDiff ℝ 2 (i.Y ∘ K) := by
    rw [show i.Y ∘ K = fun q => fderiv ℝ K q (i.speed q • (i.ω,1)) from
      funext fun q => (i.vel q).symm]
    exact i.ak.fderiv.contDiff.clm_apply (i.an.contDiff.smul contDiff_const)
  have cu : ContDiff ℝ 2 u := cg.smul
    ((crossBilinear.contDiff.comp i.normal_analytic.contDiff).clm_apply cy)
  have per (p q) (h : K p = K q) : u p = u q := by
    obtain ⟨m,n,rfl⟩ := i.emb.injective p q h
    have pk (t) : K (t+(2*π*m,2*π*n)) = K t :=
      periodic_add_int i.emb.periodicTorus.torusMap_add_θ i.emb.periodicTorus.torusMap_add_φ t m n
    have pp (t) : g (t+(2*π*m,2*π*n)) = g t :=
      periodic_add_int (fun t => by obtain ⟨x,y⟩ := t; simpa [Prod.mk_add_mk] using pg.first x y)
        (fun t => by obtain ⟨x,y⟩ := t; simpa [Prod.mk_add_mk] using pg.second x y) t m n
    simp only [u,pk,pp,i.per _ pk]
  obtain ⟨A,ca,k,ea⟩ := i.vector_trace_extension cu per
  refine ⟨A,ca,k,?_⟩
  intro φ cφ
  let v := φ ∘ K
  have cv : ContDiff ℝ 1 v := (cφ.of_le (by norm_num)).comp i.ak.contDiff
  have pv : SmoothBoundary.Periodic v :=
    ⟨fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y)),
     fun x y => congrArg φ (by simpa [K,TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))⟩
  obtain ⟨cw,wa,wu⟩ := i.weighted cg pg.first pg.second
  have av : Continuous (along i.ω v) :=
    (cv.continuous_fderiv one_ne_zero).clm_apply continuous_const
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
    unfold SmoothBoundary.flux
    simp only [ea]
    unfold u
    change i.area q * ⟪crossBilinear (g q • cross (i.N q) (i.Y (K q))) (gradient φ (K q)),i.N q⟫ = _
    rw [map_smul,smul_apply,real_inner_smul_left,crossBilinear_apply,
      curl_triple _ _ _ (i.unit q) perp,pull]
    simp only [fluxWeight,Pi.mul_apply]
    ring
  rw [i.curl_pair out axis cp ca k cφ]
  simp_rw [e]
  rw [integral_neg,← cell_eq (cw.continuous.mul av),
    parts (cw.of_le (by norm_num)) ⟨wa,wu⟩ cv pv,neg_neg]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
