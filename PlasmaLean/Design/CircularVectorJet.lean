/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetProjection

/-! # Plane derivative bounds and the linear part of a correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

def PlaneJet (n : ℕ) (d A : ℝ) (v : ℝ → Plane) : Prop :=
  Jet n 0 d A (fun x => (v x).1) ∧ Jet n 0 d A (fun x => (v x).2)

variable {n : ℕ} {d A M τ : ℝ} {E : Plane → Plane} {X v : ℝ → Plane}

theorem PlaneJet.controlled {k : ℕ} (a : PlaneJet 258 k A v) (hk : 1 ≤ (k:ℝ))
    (ha : A ≤ (k:ℝ)^18) : Controlled ((k:ℝ)^276) v := by
  have cv : ContDiff ℝ (↑(258 : ℕ)) v := a.1.smooth.prodMk a.2.smooth
  refine ⟨cv,fun t => Prod.ext (a.1.period t) (a.2.period t),?_⟩
  intro t
  have h : A*(k:ℝ)^(258-0 : ℕ) ≤ (k:ℝ)^276 := by
    rw [show 276 = (18 : ℕ) + 258 by rfl,pow_add,Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans hk) _)
  have h₁ := (a.1.bound 258 le_rfl t).trans h
  have h₂ := (a.2.bound 258 le_rfl t).trans h
  have e₁ := iterated_linear (ContinuousLinearMap.fst ℝ ℝ ℝ) 258 cv
  have e₂ := iterated_linear (ContinuousLinearMap.snd ℝ ℝ ℝ) 258 cv
  change iteratedDeriv 258 (fun x => (v x).1) = _ at e₁
  change iteratedDeriv 258 (fun x => (v x).2) = _ at e₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [Prod.norm_def]
  exact max_le h₁ h₂

theorem PlaneJet.linear (a : PlaneJet n d A v) (hd : 1 ≤ d)
    (u : PlaneJet n d M (fun t => fderiv ℝ E (X t) (1,0)))
    (w : PlaneJet n d M (fun t => fderiv ℝ E (X t) up)) (ht : |τ| ≤ M) :
    PlaneJet n d ((1+2*2^n)*M*A) (linearPart τ E X v) := by
  have eq (t : ℝ) : fderiv ℝ E (X t) (v t) =
      (v t).1 • fderiv ℝ E (X t) (1,0) + (v t).2 • fderiv ℝ E (X t) up := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp [up]
  have ma := mul_nonneg u.1.nonneg a.1.nonneg
  have bound : |τ| * A+(2^n*A*M+2^n*A*M) ≤ (1+2*2^n)*M*A := by
    linarith [mul_le_mul_of_nonneg_right ht a.1.nonneg]
  unfold PlaneJet linearPart
  simp only [eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zero_add]
  exact ⟨((a.2.scale τ).add ((a.1.mul u.1 hd).add (a.2.mul w.1 hd))).weaken hd le_rfl bound,
    ((a.1.mul u.2 hd).add (a.2.mul w.2 hd)).weaken hd le_rfl (by linarith)⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
