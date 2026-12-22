/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCriterion

/-! # Embeddedness under the inverse winding coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

def shiftedProfile (R : ℝ → ℝ → ℝ) (g : Label) (x y : ℝ) := R (g (x,y)) y

theorem shifted_emb {R z : ℝ → ℝ → ℝ} {B : Map3} {t x r b : ℝ}
    (a : WindingTrace (torusMap R z) B t x r b)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (i : EmbeddedTorus R z)
    {g : Label} (ag : AnalyticOnNhd ℝ g univ)
    (right : ∀ q : Plane, a.A (g q,q.2) = q.1)
    (left : ∀ q : Plane, g (a.A q,q.2) = q.1) :
    EmbeddedTorus (shiftedProfile R g) (shiftedProfile z g) := by
  obtain ⟨px,pu⟩ := label_periods a right left
  have ar : AnalyticOnNhd ℝ (relabel g) univ := fun q _ => (ag q trivial).prod analyticAt_snd
  have cr : ContDiff ℝ 2 (relabel g) := ar.contDiff
  refine ⟨⟨i.contDiff_R.comp cr,i.contDiff_z.comp cr,?_,?_,?_,?_⟩,?_,?_⟩
  · intro s u
    simp [shiftedProfile,px,i.per_θ_R]
  · intro s u
    simp [shiftedProfile,px,i.per_θ_z]
  · intro s u
    simp [shiftedProfile,pu,i.per_φ_R]
  · intro s u
    simp [shiftedProfile,pu,i.per_φ_z]
  · intro p q h
    obtain ⟨m,n,e⟩ := i.injective (relabel g p) (relabel g q) h
    have pa : Function.Periodic (fun y => a.A (y,p.2) - y) (2*π) := by
      intro y
      simp [a.px]
    have pb : Function.Periodic (fun u => a.A (g p+2*π*m,u)) (2*π) := fun u => a.pu _ u
    have ex : a.A (g p+2*π*m,p.2) = a.A (g p,p.2) + 2*π*m := by
      have eq := pa.zsmul m (g p)
      simp only [zsmul_eq_mul,mul_comm (m:ℝ)] at eq
      linarith
    have eu : a.A (g p+2*π*m,p.2+2*π*n) = a.A (g p+2*π*m,p.2) := by
      simpa [mul_comm] using pb.zsmul n p.2
    have es := congrArg Prod.snd e
    refine ⟨m,n,Prod.ext ?_ es⟩
    change q.1 = p.1 + 2*π*m
    calc
      q.1 = a.A (relabel g q) := (right q).symm
      _ = p.1 + 2*π*m := by
        rw [e]
        change a.A (g p+2*π*m,p.2+2*π*n) = _
        rw [eu,ex,right p]
  intro q
  change Function.Injective (fderiv ℝ (torusMap R z ∘ relabel g) q)
  rw [fderiv_comp q (ak _ trivial).differentiableAt (ar q trivial).differentiableAt]
  apply (i.immersion _).comp
  have rev : DifferentiableAt ℝ (relabel a.A) (relabel g q) :=
    ((a.aa _ trivial).prod analyticAt_snd).differentiableAt
  have eq : relabel a.A ∘ relabel g = id := funext fun u => Prod.ext (right u) rfl
  have h := fderiv_comp q rev (ar q trivial).differentiableAt
  rw [eq,fderiv_id] at h
  exact Function.LeftInverse.injective (g := fderiv ℝ (relabel a.A) (relabel g q))
    (fun v => DFunLike.congr_fun h.symm v)

end PlasmaLean.Circular.Construction.Flow.Persist
