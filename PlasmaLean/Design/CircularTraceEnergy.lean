/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellIntegral
public import PlasmaLean.Design.CircularTraceLift

/-! # A weighted energy identity for pressure traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {K B X Y O : ℝ × ℝ → Space} {w : ℝ × ℝ → ℝ} {m a b t ι : ℝ}

def ClosedLift (K O : ℝ × ℝ → Space) (m : ℝ) : Prop :=
  ∃ (F : ℝ × ℝ → ℝ) (C : NNReal), LipschitzWith C F ∧ (∀ x u, F (x+2*π,u) = F (x,u)) ∧
    (∀ x u, F (x,u+2*π) = F (x,u)+m) ∧
    ∀ q v, ⟪O q,fderiv ℝ K q v⟫ = fderiv ℝ F q v

def energyDensity (w : ℝ × ℝ → ℝ) (O B : ℝ × ℝ → Space) (q : ℝ × ℝ) :=
  w q * ‖O q - B q‖^2

def traceEnergy (w : ℝ × ℝ → ℝ) (O B : ℝ × ℝ → Space) :=
  ∫ q, energyDensity w O B q ∂angleCell

theorem LipschitzTrace.realize (h : LipschitzTrace K B t m) :
    ∃ O, ClosedLift K O m ∧ ∀ᵐ q ∂angleCell, ‖O q‖^2 - ‖B q‖^2 = 2*t := by
  obtain ⟨F,C,lip,_,fx,ft,_,_,_,dual,_,_,ae⟩ := h
  exact ⟨surfaceGrad K F,⟨F,C,lip,fx,ft,dual⟩,cell_ac.ae_le (ae.mono fun _ hq => hq.2)⟩

theorem ClosedLift.pair (h : ClosedLift K O m)
    (dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q) :
    Integrable (fun q => w q * ⟪O q,B q⟫) angleCell ∧
      (∫ q, w q * ⟪O q,B q⟫ ∂angleCell) = 2*π*m := by
  obtain ⟨F,C,lip,fx,ft,dual⟩ := h
  have eq (q) : w q * ⟪O q,B q⟫ = fderiv ℝ F q (ι,1) := by
    rw [← dual,dk,real_inner_smul_right]
  simp_rw [eq]
  exact lift_cell lip fx ft ι

theorem ClosedLift.coefficient_integrals (x : ClosedLift K X a) (y : ClosedLift K Y b)
    (dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q)
    (dot : ∀ q, ⟪X q,B q⟫ = 1 ∧ ⟪Y q,B q⟫ = -‖X q‖^2 / 2) :
    (∫ q, w q ∂angleCell) = 2*π*a ∧ (∫ q, w q * ‖X q‖^2 ∂angleCell) = -4*π*b := by
  have ex := (x.pair dk).2
  have ey := (y.pair dk).2
  simp only [fun q => (dot q).1,mul_one] at ex
  have eq (q) : w q * ‖X q‖^2 = -2 * (w q * ⟪Y q,B q⟫) := by rw [(dot q).2]; ring
  refine ⟨ex,?_⟩
  simp_rw [eq]
  rw [integral_const_mul,ey]
  ring

theorem ClosedLift.energy (o : ClosedLift K O m) (seed : ClosedLift K B (4*π))
    (cw : Continuous w) (dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q)
    (iw : (∫ q, w q ∂angleCell) = 2*π*a)
    (law : ∀ᵐ q ∂angleCell, ‖O q‖^2 - ‖B q‖^2 = 2*t) :
    Integrable (energyDensity w O B) angleCell ∧
      traceEnergy w O B = 4*π*(4*π+a*t-m) := by
  have id : energyDensity w O B =ᵐ[angleCell] fun q =>
      (2*t)*w q + 2*(w q*⟪B q,B q⟫) - 2*(w q*⟪O q,B q⟫) := by
    filter_upwards [law] with q eq
    rw [energyDensity,norm_sub_sq_real,real_inner_self_eq_norm_sq]
    linear_combination w q * eq
  obtain ⟨iB,eB⟩ := seed.pair dk
  obtain ⟨iO,eO⟩ := o.pair dk
  have i₁ := (continuous_cell cw).const_mul (2*t)
  have i₂ := iB.const_mul 2
  have i₃ := iO.const_mul 2
  refine ⟨((i₁.add i₂).sub i₃).congr id.symm,?_⟩
  have i12 : Integrable (fun q => (2*t)*w q + 2*(w q*⟪B q,B q⟫)) angleCell := i₁.add i₂
  rw [traceEnergy,integral_congr_ae id,integral_sub i12 i₃,
    integral_add i₁ i₂,integral_const_mul,integral_const_mul,integral_const_mul,iw,eB,eO]
  ring

end PlasmaLean.Circular.Construction.Flow
