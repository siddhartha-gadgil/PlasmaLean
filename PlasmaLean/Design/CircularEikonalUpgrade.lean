/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularEikonalTrace

/-! # Upgrading a twice continuously differentiable eikonal potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace

theorem smooth_eikonal_trace {R z : ℝ → ℝ → ℝ} {B : ℝ × ℝ → Space}
    {F : ℝ × ℝ → ℝ} {t m : ℝ} (emb : EmbeddedTorus R z) (cb : Continuous B)
    (cf : ContDiff ℝ 2 F) (hm : 0 < m) (fx : ∀ x u, F (x+2*π,u) = F (x,u))
    (ft : ∀ x u, F (x,u+2*π) = F (x,u)+m)
    (law : ∀ᵐ q ∂volume.prod volume, ‖surfaceGrad (torusMap R z) F q‖^2 - ‖B q‖^2 = 2*t) :
    ExactPressureTrace (torusMap R z) B (surfaceGrad (torusMap R z) F) t m := by
  obtain ⟨gx,gt⟩ := surfaceGrad_periodic (K := torusMap R z)
    (fun x u => by simpa using emb.torusMap_add_θ (x,u))
    (fun x u => by simpa using emb.torusMap_add_φ (x,u)) fx ft
  have spec := fun q => surfaceGrad_spec (F := F) (emb.immersion q)
  have cg := surfaceGrad_smooth emb.contDiff_torusMap cf emb.immersion
  refine ⟨⟨cg,gx,gt,fun q => (spec q).1,F,cf,fx,ft,fun q => (spec q).2⟩,hm,?_⟩
  have eq : (fun q => ‖surfaceGrad (torusMap R z) F q‖^2 - ‖B q‖^2) = fun _ => 2*t :=
    Measure.eq_of_ae_eq (μ := volume.prod volume) law ((cg.continuous.norm.pow 2).sub (cb.norm.pow 2)) continuous_const
  exact fun q => sub_eq_iff_eq_add'.mp (congrFun eq q)

end PlasmaLean.Circular.Construction.Flow
