/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraceEnergy
public import PlasmaLean.Design.CircularTangentCoordinates
public import PlasmaLean.Design.CircularCellWedge

/-! # An integrating factor for testing the transverse correction -/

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


def transverse (w β : ℝ × ℝ → ℝ) (X B O : ℝ × ℝ → Space) (q : ℝ × ℝ) :=
  w q * (⟪O q,X q⟫ - β q * ⟪O q,B q⟫)

def Cancels (K B X : ℝ × ℝ → Space) (w β : ℝ × ℝ → ℝ) : Prop :=
  ∀ {O m}, ClosedLift K O m →
    Integrable (transverse w β X B O) angleCell ∧
      (∫ q, transverse w β X B O q ∂angleCell) = 0

private theorem wedge_integrable {F H : ℝ × ℝ → ℝ} {C : NNReal}
    (lip : LipschitzWith C F) (ch : ContDiff ℝ 2 H) (u v : ℝ × ℝ) :
    Integrable (fun q => fderiv ℝ H q u * fderiv ℝ F q v) angleCell := by
  have c : Continuous (fun q => fderiv ℝ H q u) :=
    (ch.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply Integrable.mono' (continuous_cell (c.norm.mul (continuous_const (y := (C : ℝ)*‖v‖))))
    (c.measurable.mul (measurable_fderiv_apply_const ℝ F v)).aestronglyMeasurable
  refine Eventually.of_forall fun q => ?_
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ F q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))) (norm_nonneg _)

private theorem cancel_of_stream {H : ℝ × ℝ → ℝ} {V : ℝ × ℝ → ℝ × ℝ} {l : ℝ}
    (ch : ContDiff ℝ 2 H) (hx : ∀ x t, H (x+2*π,t) = H (x,t))
    (ht : ∀ x t, H (x,t+2*π) = H (x,t)+l)
    (dh : ∀ q, fderiv ℝ H q (ι,1) = w q * ((V q).1-ι*(V q).2))
    (dk : ∀ q, fderiv ℝ K q (ι,1) = w q • B q)
    (dv : ∀ q, fderiv ℝ K q (V q) = X q) :
    Cancels K B X w (fun q => w q * (V q).2 + fderiv ℝ H q (1,0)) := by
  intro O m h
  obtain ⟨F,C,lip,fx,ft,dual⟩ := h
  have decomp (D : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) :
      D v = v.1*D (1,0) + v.2*D (0,1) := by
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  have eq : transverse w (fun q => w q * (V q).2 + fderiv ℝ H q (1,0)) X B O =
      fun q => fderiv ℝ H q (0,1)*fderiv ℝ F q (1,0) -
        fderiv ℝ H q (1,0)*fderiv ℝ F q (0,1) := by
    funext q
    have d := dh q
    rw [decomp _ (ι,1)] at d
    have e := dual q (ι,1)
    rw [dk,real_inner_smul_right,decomp _ (ι,1)] at e
    have a := dual q (V q)
    rw [dv,decomp _ (V q)] at a
    simp only [transverse,a]
    simp only [one_mul] at d e
    linear_combination -fderiv ℝ F q (1,0) * d -
      (w q * (V q).2 + fderiv ℝ H q (1,0)) * e
  rw [eq]
  exact ⟨(wedge_integrable lip ch (0,1) (1,0)).sub (wedge_integrable lip ch (1,0) (0,1)),
    cell_wedge lip fx ft ch hx ht⟩

theorem IrrationalTorus.transverse_test {R z : ℝ → ℝ → ℝ}
    (h : IrrationalTorus p R z ι)
    (x : TraceForm (torusMap R z) X 13 a)
    (cw : ContDiff ℝ 10 w) (wx : ∀ x u, w (x+2*π,u) = w (x,u))
    (wt : ∀ x u, w (x,u+2*π) = w (x,u))
    (dk : ∀ q, fderiv ℝ (torusMap R z) q (ι,1) = w q • target p (torusMap R z q)) :
    ∃ (β : ℝ × ℝ → ℝ) (M : ℝ), 0 < M ∧ Continuous β ∧ (∀ q, |β q| ≤ M) ∧
      Cancels (torusMap R z) (target p ∘ torusMap R z) X w β := by
  obtain ⟨_,_,_,_,emb,_,_,ck,solve,_⟩ := h
  obtain ⟨V,cv,vx,vt,dv⟩ := tangent_coordinates ck (by simpa using x.1)
    emb.immersion x.2.2.2.1 (fun u t => by simpa using emb.torusMap_add_θ (u,t))
    (fun u t => by simpa using emb.torusMap_add_φ (u,t)) x.2.1 x.2.2.1
  let g := fun q => (V q).1-ι*(V q).2
  have cg : ContDiff ℝ (↑(2+3 : ℕ)) g :=
    (cv.fst.sub (contDiff_const.mul cv.snd)).of_le (by norm_num)
  obtain ⟨l,H,ch,hx,ht,d⟩ := solve 2 (by norm_num) (by norm_num) g cg
    (fun u t => by simp [g,vx]) (fun u t => by simp [g,vt])
  have dh (q) : fderiv ℝ H q (ι,1) = w q * g q := by
    obtain ⟨s,_,e,f⟩ := d q
    rw [dk] at e
    have nz : target p (torusMap R z q) ≠ 0 := by
      intro zero
      apply (show ((ι,1):ℝ × ℝ) ≠ 0 by simp)
      apply emb.immersion q
      rw [map_zero,dk,zero,smul_zero]
    rw [smul_left_injective ℝ nz e,f]
  have c2 : ContDiff ℝ 2 H := by simpa using ch
  let β := fun q => w q*(V q).2 + fderiv ℝ H q (1,0)
  have cb : Continuous β := (cw.continuous.mul cv.continuous.snd).add
    ((c2.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have shift (v : ℝ × ℝ) (l : ℝ) (e : ∀ q, H (q+v) = H q + l) (q : ℝ × ℝ) :
      fderiv ℝ H (q+v) = fderiv ℝ H q := by
    rw [← fderiv_comp_add_right,funext e,fderiv_add_const]
  obtain ⟨M,mp,b⟩ := periodic_scalar_bound cb (by
    intro u t
    have d := shift (2*π,0) 0 (by rintro ⟨x,y⟩; simp [Prod.mk_add_mk,hx]) (u,t)
    simp only [Prod.mk_add_mk,add_zero] at d
    simp only [β,vx,d,wx]) (by
    intro u t
    have d := shift (0,2*π) l (by rintro ⟨x,y⟩; simp [Prod.mk_add_mk,ht]) (u,t)
    simp only [Prod.mk_add_mk,add_zero] at d
    simp only [β,vt,d,wt])
  exact ⟨β,M,mp,cb,b,cancel_of_stream c2 hx ht dh dk dv⟩

end PlasmaLean.Circular.Construction.Flow
