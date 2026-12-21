/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPeriodicEikonal
public import PlasmaLean.Design.CircularEikonalGradient
public import PlasmaLean.Design.CircularEikonalLoops
public import PlasmaLean.Design.CircularPressureMetric

/-! # Exact pressure traces from Lipschitz potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- The tangent field is defined everywhere using the totalized derivative.
The pressure law is asserted at almost every parameter. -/
def LipschitzTrace (K B : ℝ × ℝ → Space) (t m : ℝ) : Prop :=
  ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧ Dominated (pressureMetric K B t) F ∧
    (∀ x u, F (x+2*π,u) = F (x,u)) ∧ (∀ x u, F (x,u+2*π) = F (x,u)+m) ∧
    (∀ x u, surfaceGrad K F (x+2*π,u) = surfaceGrad K F (x,u)) ∧
    (∀ x u, surfaceGrad K F (x,u+2*π) = surfaceGrad K F (x,u)) ∧
    (∀ q, surfaceGrad K F q ∈ range (fderiv ℝ K q)) ∧
    (∀ q v, ⟪surfaceGrad K F q,fderiv ℝ K q v⟫ = fderiv ℝ F q v) ∧
    (∀ᵐ u : ℝ, (∫ x in -π..π, fderiv ℝ F (x,u) (1,0)) = 0) ∧
    (∀ᵐ x : ℝ, (∫ u in -π..π, fderiv ℝ F (x,u) (0,1)) = m) ∧
    ∀ᵐ q ∂volume.prod volume, DifferentiableAt ℝ F q ∧ ‖surfaceGrad K F q‖^2 - ‖B q‖^2 = 2*t

theorem lipschitz_trace {R z : ℝ → ℝ → ℝ} {B : ℝ × ℝ → Space} {t m : ℝ} {H : ℝ × ℝ → ℝ}
    (emb : EmbeddedTorus R z) (ht : 0 ≤ t)
    (ca : Continuous (pressureMetric (torusMap R z) B t))
    (px : ∀ x u, pressureMetric (torusMap R z) B t (x+2*π,u) =
      pressureMetric (torusMap R z) B t (x,u))
    (pt : ∀ x u, pressureMetric (torusMap R z) B t (x,u+2*π) =
      pressureMetric (torusMap R z) B t (x,u))
    (h : Dominated (pressureMetric (torusMap R z) B t) H)
    (hx : ∀ x u, H (x+2*π,u) = H (x,u)) (ht' : ∀ x u, H (x,u+2*π) = H (x,u)+m) :
    LipschitzTrace (torusMap R z) B t m := by
  obtain ⟨F,C,lip,dom,fx,ft,ae⟩ := periodic_eikonal ca px pt h hx ht'
  obtain ⟨gx,gt⟩ := surfaceGrad_periodic (K := torusMap R z)
    (fun x u => by simpa using emb.torusMap_add_θ (x,u))
    (fun x u => by simpa using emb.torusMap_add_φ (x,u)) fx ft
  obtain ⟨pol,tor⟩ := lift_integrals_ae lip fx ft
  have spec := fun q => surfaceGrad_spec (F := F) (emb.immersion q)
  refine ⟨F,C,lip,dom,fx,ft,gx,gt,fun q => (spec q).1,fun q => (spec q).2,pol,tor,?_⟩
  filter_upwards [ae] with q hq
  obtain ⟨df,sat⟩ := hq
  have le := dom.derivative_le ca df
  simp only [pressureMetric,smul_apply,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    at le sat
  refine ⟨df,?_⟩
  rw [eikonal_gradient (emb.immersion q) (Real.sqrt_nonneg _) le sat,
    Real.sq_sqrt (by positivity),add_sub_cancel_left]

end PlasmaLean.Circular.Construction.Flow
