/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceFamily

/-! # Linear structure and regularity of tangent vacuum traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

/-- A periodic tangent field whose dual has a primitive with only toroidal increment. -/
def TraceForm (K Y : ℝ × ℝ → Space) (n : ℕ) (m : ℝ) : Prop :=
  ContDiff ℝ (↑n) Y ∧
  (∀ x t, Y (x+2*π,t) = Y (x,t)) ∧ (∀ x t, Y (x,t+2*π) = Y (x,t)) ∧
  (∀ q, Y q ∈ Set.range (fderiv ℝ K q)) ∧
  ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ (↑(n+1 : ℕ)) G ∧
    (∀ x t, G (x+2*π,t) = G (x,t)) ∧ (∀ x t, G (x,t+2*π) = G (x,t)+m) ∧
    ∀ q v, ⟪Y q,fderiv ℝ K q v⟫ = fderiv ℝ G q v

variable {K Y Z : ℝ × ℝ → Space} {n k : ℕ} {m l : ℝ}

theorem TraceForm.add (h : TraceForm K Y n m) (g : TraceForm K Z n l) :
    TraceForm K (fun q => Y q + Z q) n (m+l) := by
  obtain ⟨cy,yx,yt,yr,G,cg,gx,gt,dg⟩ := h
  obtain ⟨cz,zx,zt,zr,F,cf,fx,ft,df⟩ := g
  refine ⟨cy.add cz, ?_, ?_, ?_, fun q => G q + F q, cg.add cf, ?_, ?_, ?_⟩
  · intro x t
    simp only [yx,zx]
  · intro x t
    simp only [yt,zt]
  · intro q
    obtain ⟨u,hu⟩ := yr q
    obtain ⟨v,hv⟩ := zr q
    exact ⟨u+v, by rw [map_add,hu,hv]⟩
  · intro x t
    simp only [gx,fx]
  · intro x t
    simp only [gt,ft]
    ring
  intro q v
  have le : (↑(n+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have d := (cg.differentiable le q).hasFDerivAt.add (cf.differentiable le q).hasFDerivAt
  simp only [inner_add_left,dg,df]
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) d.fderiv).symm

theorem TraceForm.smul (h : TraceForm K Y n m) (c : ℝ) :
    TraceForm K (fun q => c • Y q) n (c*m) := by
  obtain ⟨cy,yx,yt,yr,G,cg,gx,gt,dg⟩ := h
  refine ⟨(contDiff_const (c := c)).smul cy, ?_, ?_, ?_, fun q => c * G q, contDiff_const.mul cg, ?_, ?_, ?_⟩
  · intro x t
    simp only [yx]
  · intro x t
    simp only [yt]
  · intro q
    obtain ⟨u,hu⟩ := yr q
    exact ⟨c • u, by rw [map_smul,hu]⟩
  · intro x t
    simp only [gx]
  · intro x t
    simp only [gt,mul_add]
  intro q v
  have le : (↑(n+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have d := (cg.differentiable le q).hasFDerivAt.const_mul c
  simp only [real_inner_smul_left,dg]
  exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) d.fderiv).symm

theorem TraceForm.of_le (h : TraceForm K Y n m) (le : k ≤ n) : TraceForm K Y k m := by
  obtain ⟨cy,yx,yt,yr,G,cg,gx,gt,dg⟩ := h
  exact ⟨cy.of_le (by exact_mod_cast le),yx,yt,yr,G,
    cg.of_le (by exact_mod_cast Nat.succ_le_succ le),gx,gt,dg⟩

variable {R z : ℝ → ℝ → ℝ} {p : Poly} {ι : ℝ}

theorem TraceForm.vacuum (h : TraceForm (torusMap R z) Y n m)
    (hn : 1 ≤ n) (emb : EmbeddedTorus R z) : VacuumTraceData R z Y m := by
  obtain ⟨cy,yx,yt,yr,G,cg,gx,gt,dg⟩ := h.of_le hn
  have c : ContDiff ℝ 1 Y := by simpa using cy
  have d : ContDiff ℝ 2 G := by norm_num at cg; exact cg
  have ck := emb.contDiff_torusMap
  obtain ⟨B,tr⟩ := ambient_trace emb yx yt
  exact ⟨c,⟨G,d,gx,gt,dg⟩,⟨B,tr,trace_current ck d gx dg tr⟩,
    fun q => ⟨yr q,vacuum_jet (emb.immersion q) (trace_symmetry ck c d dg q)⟩⟩

theorem IrrationalTorus.seed_form (h : IrrationalTorus p R z ι) (hh : IsHarmonic p) :
    TraceForm (torusMap R z) (target p ∘ torusMap R z) 1 (4*π) := by
  let K := torusMap R z
  obtain ⟨G,cg,gx,gt,dg⟩ := h.trace_potential
  obtain ⟨_,tor,_,_,_,_,_,ck,_,_,_,_,_,_,_,dk⟩ := h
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
  refine ⟨by simpa using cb,fun x t => congrArg (target p) (kx x t),
    fun x t => congrArg (target p) (kt x t),?_,G,by norm_num; exact cg,gx,gt,dg⟩
  intro q
  obtain ⟨a,pa,e,_⟩ := dk q
  refine ⟨a⁻¹ • (ι,1),?_⟩
  rw [map_smul,e,inv_smul_smul₀ pa.ne']
  rfl

end PlasmaLean.Circular.Construction.Flow
