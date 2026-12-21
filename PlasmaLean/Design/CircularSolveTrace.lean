/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceSpace

/-! # Prescribing the inner product with the seed field by a closed tangent field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.solve_trace (h : IrrationalTorus p R z ι)
    (n : ℕ) (le : n+4 ≤ 17) {g : ℝ × ℝ → ℝ}
    (cg : ContDiff ℝ (↑(n+4 : ℕ)) g) (gx : ∀ x t, g (x+2*π,t) = g (x,t))
    (gt : ∀ x t, g (x,t+2*π) = g (x,t)) :
    let K := torusMap R z
    ∃ (X : ℝ × ℝ → Space) (m : ℝ), TraceForm K X n m ∧
      ∀ q, ⟪X q,target p (K q)⟫ = g q := by
  intro K
  obtain ⟨_,tor,_,_,emb,_,_,ck,solve,_⟩ := h
  have tp := (tor 1 one_pos).periodicTorus
  have kx (x t : ℝ) : K (x+2*π,t) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_θ (x,t)
  have kt (x t : ℝ) : K (x,t+2*π) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_φ (x,t)
  obtain ⟨m,F,cf,fx,ft,d⟩ := solve (n+1) (by omega) le g cg gx gt
  have cx := surfaceGrad_order n
    (ck.of_le (by exact_mod_cast (show n+1 ≤ 17 by omega))) cf emb.immersion
  obtain ⟨px,pt⟩ := surfaceGrad_periodic kx kt fx ft
  have spec := fun q => surfaceGrad_spec (F := F) (emb.immersion q)
  refine ⟨surfaceGrad K F,m,⟨cx,px,pt,fun q => (spec q).1,F,cf,fx,ft,fun q => (spec q).2⟩,?_⟩
  intro q
  obtain ⟨a,pa,dk,df⟩ := d q
  have e := (spec q).2 (ι,1)
  rw [dk,df,real_inner_smul_right] at e
  exact mul_left_cancel₀ pa.ne' e

end PlasmaLean.Circular.Construction.Flow
