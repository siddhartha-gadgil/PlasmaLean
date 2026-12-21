/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureTrace

/-! # Ambient representatives and vanishing loop currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace

variable {R z : ℝ → ℝ → ℝ} {Y : ℝ × ℝ → Space}

/-- Descent to the embedded torus suffices to fix the ambient values used in circulation. -/
theorem ambient_trace (emb : EmbeddedTorus R z)
    (px : ∀ x t, Y (x+2*π,t) = Y (x,t)) (pt : ∀ x t, Y (x,t+2*π) = Y (x,t)) :
    ∃ B : Space → Space, ∀ q, B (torusMap R z q) = Y q := by
  refine ⟨Y ∘ Function.invFun (torusMap R z),?_⟩
  intro q
  obtain ⟨m,n,h⟩ := emb.injective q (Function.invFun (torusMap R z) (torusMap R z q))
    Function.apply_invFun_apply.symm
  rw [Function.comp_apply,h]
  rcases q with ⟨x,t⟩
  have ex : Function.Periodic (fun x => Y (x,t+n • (2*π))) (2*π) := fun x => px x _
  have et : Function.Periodic (fun t => Y (x,t)) (2*π) := pt x
  simpa [Prod.mk_add_mk,zsmul_eq_mul,mul_comm (m : ℝ),mul_comm (n : ℝ)] using
    (ex.zsmul m x).trans (et.zsmul n t)

/-- A periodic potential for the poloidal component gives zero enclosed current. -/
theorem trace_current {B : Space → Space} {G : ℝ × ℝ → ℝ}
    (ck : ContDiff ℝ 2 (torusMap R z)) (cg : ContDiff ℝ 2 G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t))
    (dual : ∀ q v, ⟪Y q,fderiv ℝ (torusMap R z) q v⟫ = fderiv ℝ G q v)
    (tr : ∀ q, B (torusMap R z q) = Y q) (μ₀ t : ℝ) :
    loopCurrent μ₀ B R z t = 0 := by
  have d (x : ℝ) : HasDerivAt (fun u => (u,t)) (1,0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
  have eq : (fun x => ⟪B (poloidalLoop R z t x),deriv (poloidalLoop R z t) x⟫) =
      deriv (fun x => G (x,t)) := by
    funext x
    have dk : HasDerivAt (torusMap R z ∘ fun u => (u,t)) (fderiv ℝ (torusMap R z) (x,t) (1,0)) x :=
      ((ck.differentiable (by norm_num) (x,t)).hasFDerivAt).comp_hasDerivAt x (d x)
    have dg : HasDerivAt (fun u => G (u,t)) (fderiv ℝ G (x,t) (1,0)) x :=
      ((cg.differentiable (by norm_num) (x,t)).hasFDerivAt).comp_hasDerivAt x (d x)
    change HasDerivAt (poloidalLoop R z t) _ x at dk
    rw [dk.deriv,dg.deriv,← dual,← tr]
    rfl
  have c : ContDiff ℝ 1 (fun x => G (x,t)) :=
    (cg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (contDiff_id.prodMk contDiff_const)
  have e := gx (-π) t
  rw [show -π + 2*π = π by ring] at e
  unfold loopCurrent poloidalCirculation lineIntegral
  rw [eq,intervalIntegral.integral_deriv_eq_sub (fun x _ => c.differentiable one_ne_zero x)
    ((c.continuous_deriv le_rfl).intervalIntegrable _ _),e,sub_self,zero_div]

end PlasmaLean.Circular.Construction.Flow
