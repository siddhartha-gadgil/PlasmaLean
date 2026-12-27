/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffPulse
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Driven fields of the kinetic pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
open Vacuum
open scoped ContDiff

open Bath.Burn.Rel.Flight.Species

open Bath.Burn.Rel.Flight
def vector (a : Space → ℝ) (e : Space) (x : Space) := a x • e

variable {a : Space → ℝ}

theorem vector_d (c : ContDiff ℝ 1 a) (e x v : Space) :
    fderiv ℝ (vector a e) x v = fderiv ℝ a x v • e := by
  unfold vector
  rw [fderiv_smul_const (c.differentiable one_ne_zero x)]
  rfl

theorem vector_div (c : ContDiff ℝ 1 a) (e x : Space) :
    fieldDiv (vector a e) x = fderiv ℝ a x e := by
  have h : e = e 0 • coord 0 + e 1 • coord 1 + e 2 • coord 2 := by
    ext i
    fin_cases i <;> simp [coord]
  nth_rw 2 [h]
  simp [fieldDiv,divOp,vector_d c,coordVec,coord,Fin.sum_univ_three]
  ring

theorem vector_curl (c : ContDiff ℝ 1 a) (e x v : Space) :
    ⟪v,fieldCurl (vector a e) x⟫ = fderiv ℝ a x (cross e v) := by
  have h : cross e v = cross e v 0 • coord 0 + cross e v 1 • coord 1 + cross e v 2 • coord 2 := by
    ext i
    fin_cases i <;> simp [coord]
  rw [h]
  simp [fieldCurl,curlOp,vector_d c,coordVec,coord,Fin.sum_univ_three,cross,crossProduct,
    PiLp.inner_apply]
  ring

def ePiece (a : Space → ℝ) (e : Space) (J : Space → Space) (ρ : Space → ℝ)
    (r : ℝ) (θ : Ray) (x : Space) :=
  -a (x-r • (θ:Space))*⟪J x,e⟫ + r * fderiv ℝ a (x-r • (θ:Space))
    (ρ x • e + ⟪J x,e⟫ • (θ:Space))

def bPiece (a : Space → ℝ) (e : Space) (J : Space → Space)
    (r : ℝ) (θ : Ray) (x : Space) :=
  r * fderiv ℝ a (x-r • (θ:Space)) (cross e (J x))

theorem magnetic_vector (c : ContDiff ℝ 1 a) (e : Space) (J : Space → Space) (r : ℝ) :
    magneticKernel J (vector a e) r =
      1/(4*π) * ∫ θ : Ray, (∫ x, bPiece a e J r θ x) ∂sphereLaw := by
  simp only [magneticKernel,bPiece,vector_curl c,integral_const_mul]
  ring

theorem angular_int {F : Ray → Space → ℝ} (r : ℝ) {K : Set Space} (k : IsCompact K)
    (c : Continuous (Function.uncurry F))
    (z : ∀ (θ : Ray) x, x - r • (θ:Space) ∉ K → F θ x = 0) :
    Integrable (Function.uncurry F) (sphereLaw.prod volume) := by
  apply c.integrable_of_hasCompactSupport
  let f (p : Ray × Space) := (p.1,p.2 + r • (p.1:Space))
  apply HasCompactSupport.intro ((isCompact_univ.prod k).image (show Continuous f by unfold f; fun_prop))
  rintro ⟨θ,x⟩ h
  exact z θ x (fun b => h ⟨(θ,x-r • (θ:Space)),⟨mem_univ _,b⟩,by simp [f]⟩)

theorem electric_vector (c : ContDiff ℝ 1 a) (k : HasCompactSupport a) (e : Space)
    {J : Space → Space} {ρ : Space → ℝ} (j : Continuous J) (q : Continuous ρ) (r : ℝ) :
    electricKernel J ρ (vector a e) r =
      1/(4*π) * ∫ θ : Ray, (∫ x, ePiece a e J ρ r θ x) ∂sphereLaw := by
  let F (θ : Ray) (x : Space) := -⟪J x,vector a e (x-r • (θ:Space)) -
    r • fderiv ℝ (vector a e) (x-r • (θ:Space)) (θ:Space)⟫
  let G (θ : Ray) (x : Space) := ρ x * fieldDiv (vector a e) (x-r • (θ:Space))
  have m := c.continuous
  have d := c.continuous_fderiv (by simp)
  have i : Integrable (Function.uncurry F) (sphereLaw.prod volume) := by
    apply angular_int r k.isCompact
    · unfold Function.uncurry F
      simp_rw [vector_d c]
      unfold vector
      fun_prop
    intro θ x h
    have l := (notMem_tsupport_iff_eventuallyEq.mp h)
    simp [F,vector_d c,l.fderiv_eq,vector,image_eq_zero_of_notMem_tsupport h]
  have o : Integrable (Function.uncurry G) (sphereLaw.prod volume) := by
    apply angular_int r k.isCompact
    · unfold Function.uncurry G
      simp_rw [vector_div c]
      fun_prop
    intro θ x h
    simp [G,vector_div c,(notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  have eq (θ x) : ePiece a e J ρ r θ x = F θ x + r * G θ x := by
    unfold F G ePiece
    rw [vector_div c,vector_d c,map_add,map_smul,map_smul,inner_sub_right,real_inner_smul_right,
      real_inner_smul_right,vector,real_inner_smul_right]
    simp [smul_eq_mul]
    ring
  have h : (∫ θ : Ray, (∫ x, ePiece a e J ρ r θ x) ∂sphereLaw) =
      (∫ θ : Ray, (∫ x, F θ x) ∂sphereLaw) + r * ∫ θ : Ray, (∫ x, G θ x) ∂sphereLaw := by
    erw [← integral_const_mul,← integral_add i.integral_prod_left (o.integral_prod_left.const_mul r)]
    apply integral_congr_ae
    filter_upwards [i.prod_right_ae,o.prod_right_ae] with θ l y
    simp_rw [eq]
    erw [integral_add l (y.const_mul r),integral_const_mul]
  rw [h]
  unfold electricKernel F G
  ring

open Bath.Burn.Rel.Flight.Species

theorem localJ_cont (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
    (f : Total) : Continuous (localJ m q pm k f) := by
  have d := readE.integrable_comp (L1.integrable_coeFn (current m q pm f))
  have g := k.compact.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    k.smooth.continuous d.locallyIntegrable
  rw [← convolution_flip] at g
  exact g

theorem localQ_cont (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel)
    (f : Total) : Continuous (localQ q k f) := by
  have g := k.compact.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    k.smooth.continuous (charge_int q f).locallyIntegrable
  rw [← convolution_flip] at g
  unfold localQ
  simp_rw [mul_comm (Bath.Burn.Rel.Flight.Species.density _ _ _)]
  exact g

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields Set MeasureTheory Filter Topology MaxwellGroup Flight Flight.Species RelJump
open MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (v : Pulse a h m pm k p D δ R x₀ u₀ u f)

/- Retarded Maxwell kernels with every spatial derivative on a scalar probe. -/
include v in
theorem Pulse.scalar_retarded
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0)
    (t : Window T) {b : Space → ℝ} (c : ContDiff ℝ ∞ b) (w : HasCompactSupport b)
    (e : Space) :
    let Y := u t - MaxwellGroup.free t.val u₀
    let J := fun s => localJ m q pm k (f s)
    let Q := fun s => localQ q k (f s)
    (∫ x, b x * ⟪readE (Y x),e⟫) =
      (∫ s in (0:ℝ)..t.val, 1/(4*Real.pi) * ∫ θ : Ray,
        (∫ x, ePiece b e (J s) (Q s) (t.val-s) θ x) ∂sphereLaw) ∧
    (∫ x, b x * ⟪readB (Y x),e⟫) =
      ∫ s in (0:ℝ)..t.val, 1/(4*Real.pi) * ∫ θ : Ray,
        (∫ x, bPiece b e (J s) (t.val-s) θ x) ∂sphereLaw := by
  have g := v.retarded z t (A:=vector b e) (c.smul contDiff_const) w.smul_right
  have d := c.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  dsimp only at g ⊢
  simp_rw [electric_vector d w e (localJ_cont m q pm k _) (localQ_cont q k _),
    magnetic_vector d e,vector,real_inner_smul_right] at g
  exact g

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
