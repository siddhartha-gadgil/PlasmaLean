/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSymbol
public import PlasmaLean.Design.CircularWallComplexTests

/-! # Bounded directional derivative of a wall frame coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

theorem frame_lower {R z : ℝ → ℝ → ℝ} {X : Space → Space} {U : Plane → Plane} {a : Label}
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (du : ∀ q, fderiv ℝ (torusMap R z) q (U q) = X (torusMap R z q))
    (aa : AnalyticOnNhd ℝ a univ)
    (pa : ∀ d, (∀ q, torusMap R z (q+d) = torusMap R z q) → ∀ q, a (q+d) = a q) :
    Continuous (direction U a) ∧ ∃ M : ℝ, 0 < M ∧ ∀ q, |direction U a q| ≤ M := by
  obtain ⟨V,av,dv⟩ := wall_components ak emb.immersion ax (fun q => ⟨U q,du q⟩)
  have eq : U = V := funext fun q => emb.immersion q ((du q).trans (dv q).symm)
  have cu : Continuous U := eq.symm ▸ av.continuous
  have c : Continuous (direction U a) := continuous_iff_continuousAt.mpr fun q =>
    (aa q (mem_univ _)).fderiv.continuousAt.clm_apply cu.continuousAt
  have per (d : Plane) (e : ∀ q, torusMap R z (q+d) = torusMap R z q) (q : Plane) :
      direction U a (q+d) = direction U a q := by
    have h : fderiv ℝ (torusMap R z) (q+d) = fderiv ℝ (torusMap R z) q := by
      rw [← fderiv_comp_add_right,funext e]
    have u : U (q+d) = U q := by
      apply emb.immersion (q+d)
      rw [du,e,h,du]
    unfold direction
    rw [u,← fderiv_comp_add_right,funext (pa d e)]
  exact ⟨c,periodic_scalar_bound c
    (fun s t => by simpa using per (2*π,0) emb.periodicTorus.torusMap_add_θ (s,t))
    (fun s t => by simpa using per (0,2*π) emb.periodicTorus.torusMap_add_φ (s,t))⟩

end PlasmaLean.Circular.Construction.Flow.Persist
