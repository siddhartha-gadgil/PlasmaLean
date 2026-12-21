/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularDenseTurns
public import PlasmaLean.Design.CircularFlow
public import PlasmaLean.Design.CircularDropSecant
public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded

/-! # Averaging a meridional derivative along an irrational flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Real Forms CoilControl

private theorem line_diff {f : Plane → ℝ} (df : Differentiable ℝ f) (x v : Plane) (t : ℝ) :
    HasDerivAt (fun u : ℝ => f (x+u • v)) (fderiv ℝ f (x+t • v) v) t := by
  have d : HasDerivAt (fun u : ℝ => x + u • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (df _).hasFDerivAt.comp_hasDerivAt t d

private theorem angle_along {f : Plane → ℝ} (df : Differentiable ℝ f)
    {ω δ D T h : ℝ} (pd : 0 < D) (pt : 0 < T) (ph : 0 < h)
    (flow : ∀ z, |fderiv ℝ f z (ω,1)| ≤ δ)
    (lip : ∀ z w, |fderiv ℝ f z (1,0) - fderiv ℝ f w (1,0)| ≤ D * ‖z-w‖)
    (z : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |fderiv ℝ f (z+s • (ω,1)) (1,0) - fderiv ℝ f z (1,0)| ≤ 2*(δ*T)/h + 2*D*h := by
  let y := z+s • (ω,1)
  let G := fun x => fderiv ℝ f x (1,0)
  let e : Plane := (1,0)
  have near (x : Plane) (u : ℝ) (hu : u ∈ Icc 0 (0+h)) : |G (x+u • e) - G x| ≤ D*h := by
    refine (lip _ x).trans (mul_le_mul_of_nonneg_left ?_ pd.le)
    simpa [e,norm_smul,Real.norm_of_nonneg hu.1,Prod.norm_def,ph.le] using hu.2
  have a := secant_step (f := fun t => f (y+t • e) - f (z+t • e))
    (g := fun t => G (y+t • e) - G (z+t • e)) (A := δ*T) (B := 2*D*h) (x := 0) ph
    (fun u _ => (line_diff df y e u).sub (line_diff df z e u))
  have r : |G (y+(0:ℝ) • e) - G (z+(0:ℝ) • e)| ≤ 2*(δ*T)/h + 2*D*h := by
    apply a
    · intro t _
      have b := variation_step (f := fun u => f (z+t • e + u • (ω,1)))
        (g := fun u => fderiv ℝ f (z+t • e + u • (ω,1)) (ω,1))
        (x := 0) pt (fun u _ => line_diff df (z+t • e) (ω,1) u)
        (fun _ _ => flow _) s (by simpa using hs)
      simpa only [y,zero_smul,add_zero,add_right_comm z (s • (ω,1))] using b
    · intro t ht
      simp only [zero_smul,add_zero]
      have l := abs_le.mp (near y t ht)
      have m := abs_le.mp (near z t ht)
      rw [abs_le]
      constructor <;> linarith
  simpa [G,y] using r

theorem angle_average {ω c D : ℝ} (irr : Irrational ω) (pc : 0 < c) (pd : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Plane → ℝ) (b k : ℝ), Differentiable ℝ f →
      (∀ x y, f (x+2*π,y) = f (x,y)+2*π*b) →
      (∀ x y, f (x,y+2*π) = f (x,y)+2*π*k) →
      (∀ z, |fderiv ℝ f z (ω,1)| ≤ δ) →
      (∀ z w, |fderiv ℝ f z (1,0) - fderiv ℝ f w (1,0)| ≤ D * ‖z-w‖) →
      ∀ z, |fderiv ℝ f z (1,0)-b| < c := by
  let h := c/(8*D)
  have ph : 0 < h := by unfold h; positivity
  obtain ⟨T,pt,hit⟩ := dense_turns irr ph
  let δ := c*h/(8*T)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro f b k df pa pu flow lip z
  let G := fun x => fderiv ℝ f x (1,0)
  have period {d : Plane} {l : ℝ} (eq : ∀ x, f (x+d) = f x + l) (x : Plane) :
      G (x+d) = G x := by
    unfold G
    rw [← fderiv_comp_add_right,funext eq,fderiv_add_const]
  have ax : ∀ p, G (p+(2*π,0)) = G p := period (l := 2*π*b)
    (fun ⟨x,y⟩ => by simpa using pa x y)
  have ux : ∀ p, G (p+(0,2*π)) = G p := period (l := 2*π*k)
    (fun ⟨x,y⟩ => by simpa using pu x y)
  have d (t : ℝ) : HasDerivAt (fun s => f (s,0)) (G (t,0)) t :=
    (df (t,0)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s,0)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))
  obtain ⟨t,_,et⟩ := exists_hasDerivAt_eq_slope (fun t => f (t,0)) (fun t => G (t,0)) two_pi_pos
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  have eb : G (t,0) = b := by
    rw [et,sub_zero,div_eq_iff two_pi_pos.ne']
    linarith [show f (2*π,0) = f (0,0)+2*π*b by simpa using pa 0 0]
  obtain ⟨s,hs,m,n,reach⟩ := hit z (t,0)
  have ep : G ((t,0)+(m • (2*π),n • (2*π))) = b := by
    simpa [zsmul_eq_mul,mul_comm (2*π)] using (periodic_add_int ax ux (t,0) m n).trans eb
  have close := (lip _ _).trans_lt (mul_lt_mul_of_pos_left reach pd)
  change |G (z+s • (ω,1)) - G ((t,0)+(m • (2*π),n • (2*π)))| < _ at close
  rw [ep] at close
  have travel := angle_along df pd pt ph flow lip z hs
  have hd : D*h = c/8 := by unfold h; field_simp
  have fee : 2*(δ*T)/h = c/4 := by unfold δ; field_simp; norm_num
  rw [fee] at travel
  rw [abs_lt]
  unfold G at close
  obtain ⟨l,u⟩ := abs_lt.mp close
  obtain ⟨a,b'⟩ := abs_le.mp travel
  constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow
