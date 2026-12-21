/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressurePrimitive
public import PlasmaLean.Design.CircularTorusClock
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # The linear pressure equation on the physically relabelled torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract CircleEquation

/-- A signed source can be integrated along the field, allowing a toroidal
period and retaining zero poloidal increment. -/
def PressureSolver (p : Poly) (K : ℝ × ℝ → Space) (ι : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → n+3 ≤ 17 → ∀ g : ℝ × ℝ → ℝ,
    ContDiff ℝ (↑(n+3 : ℕ)) g → (∀ x t, g (x+2*π,t) = g (x,t)) →
    (∀ x t, g (x,t+2*π) = g (x,t)) →
    ∃ (m : ℝ) (F : ℝ × ℝ → ℝ), ContDiff ℝ (↑n) F ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K q (ι,1) = a • target p (K q) ∧
        fderiv ℝ F q (ι,1) = a * g q

def PressurePrimitive (p : Poly) (K : ℝ × ℝ → Space) (ι : ℝ) : Prop :=
  ContDiff ℝ 17 K ∧ PressureSolver p K ι ∧ ∃ (m : ℝ) (F : ℝ × ℝ → ℝ), 0 < m ∧ ContDiff ℝ 11 F ∧
    (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
    ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K q (ι,1) = a • target p (K q) ∧
      fderiv ℝ F q (ι,1) = a

private theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} {ι x t : ℝ} {v : E} (cg : Differentiable ℝ G)
    (d : HasDerivAt (fun u => G (x+u*ι,t+u)) v 0) :
    fderiv ℝ G (x,t) (ι,1) = v := by
  have l : HasDerivAt (fun u : ℝ => (x+u*ι,t+u)) (ι,1) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ι).const_add x).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add t)
  simpa using ((cg _).hasFDerivAt.comp_hasDerivAt 0 l).unique d

theorem relabel_pressure {τ s r : ℝ} (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (k : ℤ) {Y : ℝ → ℝ → Plane} (cy : ContDiff ℝ 17 (Function.uncurry Y))
    (px : ∀ x φ, Y (x+2*π) φ = Y x φ) (py : ∀ x φ, Y x (φ+2*π) = Y x φ)
    (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ)))
    (dy : ∀ x φ, HasDerivAt (fun t => Y (x+t*(shift τ s r / (2*π))) (φ+t))
      (speed p φ (Y x φ)) 0) :
    let R := fun x φ : ℝ => 1+(Y (k*φ-x) φ).1
    let z := fun x φ : ℝ => (Y (k*φ-x) φ).2
    PressurePrimitive p (torusMap R z) (k-shift τ s r / (2*π)) := by
  intro R z
  let ι := shift τ s r / (2*π)
  let A := fun q : ℝ × ℝ => (k*q.2-q.1,q.2)
  have ca : ContDiff ℝ 17 A := by unfold A; fun_prop
  have ek : torusMap R z = torusPoint Y ∘ A := by
    funext q
    change cylPoint (1+(Y (k*q.2-q.1) q.2).1) q.2 (Y (k*q.2-q.1) q.2).2 = _
    rw [cyl_position]
    rfl
  rw [ek]
  have ck := (torusPoint_smooth cy).comp ca
  have cx (x t : ℝ) : torusClock p Y (x+2*π,t) = torusClock p Y (x,t) := by
    simp only [torusClock,px]
  have ct (x t : ℝ) : torusClock p Y (x,t+2*π) = torusClock p Y (x,t) := by
    simp only [torusClock,py,field,position,circle,angular,sin_add_two_pi,cos_add_two_pi]
  have solve : PressureSolver p (torusPoint Y ∘ A) (k-ι) := by
    intro n hn le g cg gx gt
    have r : (↑(n+3 : ℕ) : WithTop ℕ∞) ≤ 17 := by exact_mod_cast le
    have c := ((torusClock_smooth cy pr ha).of_le r).mul (cg.comp (ca.of_le r))
    let f := fun q => torusClock p Y q * g (A q)
    have ax (x t : ℝ) : f (x+2*π,t) = f (x,t) := by
      simp only [f,cx,A]
      rw [← gx _ t,show k*t-(x+2*π)+2*π = k*t-x by ring]
    have at' (x t : ℝ) : f (x,t+2*π) = f (x,t) := by
      have h : Function.Periodic (fun y => g (y,t)) (2*π) := fun y => gx y t
      simp only [f,ct,A]
      rw [gt,show k*(t+2*π)-x = k*t-x + k • (2*π) by rw [zsmul_eq_mul]; ring]
      exact congrArg (torusClock p Y (x,t) * ·) (h.zsmul k (k*t-x))
    obtain ⟨m,F,cF,fx,ft,dF⟩ := pressure_primitive_order n hf ht hs (f := f) c ax at'
    have cf := cF.comp (ca.of_le (by exact_mod_cast (show n ≤ 17 by omega)))
    refine ⟨m,F ∘ A,cf,?_,?_,?_⟩
    · intro x t
      simp only [Function.comp_apply,A]
      rw [← fx _ t,show k*t-(x+2*π)+2*π = k*t-x by ring]
    · intro x t
      have h : Function.Periodic (fun y => F (y,t)) (2*π) := fun y => fx y t
      simp only [Function.comp_apply,A]
      rw [ft,show k*(t+2*π)-x = k*t-x + k • (2*π) by rw [zsmul_eq_mul]; ring]
      exact congrArg (· + m) (h.zsmul k (k*t-x))
    rintro ⟨x,t⟩
    have path (u : ℝ) : A (x+u*(k-ι),t+u) = (k*t-x+u*ι,t+u) := by
      simp only [A]
      congr 1
      ring
    refine ⟨_,torusClock_pos pr ha (A (x,t)),?_,?_⟩
    · apply line_deriv (ck.differentiable (by norm_num))
      change HasDerivAt (fun u => torusPoint Y (A (x+u*(k-ι),t+u))) _ _
      simp only [path]
      exact torusPoint_deriv ha dy (k*t-x) t
    · apply line_deriv (cf.differentiable (by exact_mod_cast (show n ≠ 0 by omega)))
      change HasDerivAt (fun u => F (A (x+u*(k-ι),t+u))) _ _
      simp only [path]
      have e := dF (k*t-x) t
      unfold f at e
      rw [show A (k*t-x,t) = (x,t) by simp [A]] at e
      exact e
  obtain ⟨m,F,pm,cF,fx,ft,dF⟩ := pressure_primitive hf ht hs
    (torusClock_smooth cy pr ha) (torusClock_pos pr ha) cx ct
  have cf := cF.comp (ca.of_le (by norm_num))
  refine ⟨ck,solve,m,F ∘ A,pm,cf,?_,?_,?_⟩
  · intro x t
    simp only [Function.comp_apply,A]
    rw [← fx _ t,show k*t-(x+2*π)+2*π = k*t-x by ring]
  · intro x t
    have h : Function.Periodic (fun y => F (y,t)) (2*π) := fun y => fx y t
    simp only [Function.comp_apply,A]
    rw [ft,show k*(t+2*π)-x = k*t-x + k • (2*π) by rw [zsmul_eq_mul]; ring]
    exact congrArg (· + m) (h.zsmul k (k*t-x))
  rintro ⟨x,t⟩
  have path (u : ℝ) : A (x+u*(k-ι),t+u) = (k*t-x+u*ι,t+u) := by
    simp only [A]
    congr 1
    ring
  refine ⟨_,torusClock_pos pr ha (A (x,t)),?_,?_⟩
  · apply line_deriv (ck.differentiable (by norm_num))
    change HasDerivAt (fun u => torusPoint Y (A (x+u*(k-ι),t+u))) _ _
    simp only [path]
    exact torusPoint_deriv ha dy (k*t-x) t
  · apply line_deriv (cf.differentiable (by norm_num))
    change HasDerivAt (fun u => F (A (x+u*(k-ι),t+u))) _ _
    simp only [path]
    exact dF (k*t-x) t

end PlasmaLean.Circular.Construction.Flow
