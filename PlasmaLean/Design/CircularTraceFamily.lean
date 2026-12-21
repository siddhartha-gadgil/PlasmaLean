/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceCurrent
public import PlasmaLean.Design.CircularTracePotential
public import PlasmaLean.Design.CircularTraceSymmetry
public import PlasmaLean.Design.CircularVacuumJet

/-! # A family of closed tangent fields with zero poloidal current and vacuum first jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}

open Fields Forms Contract
open scoped RealInnerProductSpace

/-- Data on a surface. The ambient representative records values only.
The derivative A is a compatible first jet at q, with no extension asserted. -/
def VacuumTraceData (R z : ℝ → ℝ → ℝ) (Y : ℝ × ℝ → Space) (m : ℝ) : Prop :=
  let K := torusMap R z
  ContDiff ℝ 1 Y ∧
  (∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 2 G ∧
    (∀ x t, G (x+2*π,t) = G (x,t)) ∧ (∀ x t, G (x,t+2*π) = G (x,t)+m) ∧
    ∀ q v, ⟪Y q,fderiv ℝ K q v⟫ = fderiv ℝ G q v) ∧
  (∃ B : Space → Space, (∀ q, B (K q) = Y q) ∧ ∀ μ₀ t, loopCurrent μ₀ B R z t = 0) ∧
  ∀ q, Y q ∈ range (fderiv ℝ K q) ∧
    ∃ A : Space →L[ℝ] Space, (∀ v, A (fderiv ℝ K q v) = fderiv ℝ Y q v) ∧
      divOp A = 0 ∧ curlOp A = 0

variable {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.trace_family (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    let K := torusMap R z
    ∃ (X : ℝ × ℝ → Space) (m M : ℝ), 0 < m ∧ 0 < M ∧
      (∀ q, ⟪X q,target p (K q)⟫ = 1 ∧ ‖X q‖^2 ≤ M) ∧
      ∀ L c : ℝ, VacuumTraceData R z (fun q => L • target p (K q) + c • X q) (L*(4*π)+c*m) := by
  intro K
  obtain ⟨G,cg,gx,gt,dg⟩ := h.trace_potential
  obtain ⟨F,X,m,M,cf,cx,pm,bm,fx,ft,px,pt,d⟩ := h.pressure_trace
  obtain ⟨_,tor,_,_,emb,_,_,ck,_,_,_,_,_,_,_,dk⟩ := h
  have t := tor 1 one_pos
  have kx (x t' : ℝ) : K (x+2*π,t') = K (x,t') := by
    simpa [K,Prod.mk_add_mk] using t.periodicTorus.torusMap_add_θ (x,t')
  have kt (x t' : ℝ) : K (x,t'+2*π) = K (x,t') := by
    simpa [K,Prod.mk_add_mk] using t.periodicTorus.torusMap_add_φ (x,t')
  have vb : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have cb : ContDiff ℝ 1 (target p ∘ K) := by
    rw [contDiff_iff_contDiffAt]
    intro q
    have mem : K q ∈ domain := by
      change 0 < (torusMap R z q) 0 ^ 2 + (torusMap R z q) 1 ^ 2
      rw [torusMap_axis_dist]
      exact pow_pos (t.R_pos _ _) _
    exact ((vb.contDiffOn.contDiffAt (vb.isOpen.mem_nhds mem)).of_le (by norm_num)).comp q
      (ck.contDiffAt.of_le (by norm_num))
  refine ⟨X,m,M,pm,bm,?_,?_⟩
  · intro q
    obtain ⟨_,_,dot,b⟩ := d q
    have hb := (b 1 1 one_pos).2
    rw [pressure_error dot one_pos] at hb
    exact ⟨dot,by simpa using hb⟩
  intro L c
  let Y := fun q => L • target p (K q) + c • X q
  let U := fun q => L * G q + c * F q
  have cy : ContDiff ℝ 1 Y := ((contDiff_const (c := L)).smul cb).add ((contDiff_const (c := c)).smul cx)
  have cu : ContDiff ℝ 2 U :=
    (contDiff_const.mul cg).add (contDiff_const.mul (cf.of_le (by norm_num)))
  have ux (x t : ℝ) : U (x+2*π,t) = U (x,t) := by simp only [U,gx,fx]
  have ut (x t : ℝ) : U (x,t+2*π) = U (x,t)+(L*(4*π)+c*m) := by
    simp only [U,gt,ft]
    ring
  have dual (q v : ℝ × ℝ) : ⟪Y q,fderiv ℝ K q v⟫ = fderiv ℝ U q v := by
    have du := (((cg.differentiable (by norm_num) q).hasFDerivAt).const_mul L).add
      (((cf.differentiable (by norm_num) q).hasFDerivAt).const_mul c)
    unfold Y
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,dg,(d q).2.1]
    exact (congrArg (fun l : ℝ × ℝ →L[ℝ] ℝ => l v) du.fderiv).symm
  have yx (x t : ℝ) : Y (x+2*π,t) = Y (x,t) := by simp only [Y,kx,px]
  have yt (x t : ℝ) : Y (x,t+2*π) = Y (x,t) := by simp only [Y,kt,pt]
  obtain ⟨B,tr⟩ := ambient_trace emb yx yt
  have c2 : ContDiff ℝ 2 K := ck.of_le (by norm_num)
  refine ⟨cy,⟨U,cu,ux,ut,dual⟩,⟨B,tr,trace_current c2 cu ux dual tr⟩,?_⟩
  intro q
  refine ⟨?_,vacuum_jet (emb.immersion q) (trace_symmetry c2 cy cu dual q)⟩
  obtain ⟨a,pa,e,_⟩ := dk q
  obtain ⟨w,hw⟩ := (d q).1
  refine ⟨(L/a) • (ι,1) + c • w,?_⟩
  rw [map_add,map_smul,map_smul,e,hw,smul_smul,div_mul_cancel₀ _ pa.ne']

end PlasmaLean.Circular.Construction.Flow
