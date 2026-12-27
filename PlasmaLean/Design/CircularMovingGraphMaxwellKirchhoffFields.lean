/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffCharge
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosinePhysical
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothUnit
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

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
variable {A : Space → Space} {g : ℝ → State} {ρ : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {t : ℝ}

theorem positive_current {U : State} {j : Space → Space} (u : ∀ᵐ x, U x = -injection (j x)) :
    reverse U = U := by
  apply Lp.ext
  filter_upwards [u,reverse_ae U] with x a b
  rw [b,a]
  ext i
  fin_cases i <;> simp [parity,injection]

theorem cast_interval (f : ℝ → ℝ) (t : ℝ) :
    (∫ x in (0:ℝ)..t, Complex.ofReal (f x)) = Complex.ofReal (∫ x in (0:ℝ)..t, f x) := by
  rw [intervalIntegral,intervalIntegral,integral_complex_ofReal,integral_complex_ofReal,
    Complex.ofReal_sub]

def electricKernel (J : Space → Space) (ρ : Space → ℝ) (A : Space → Space) (r : ℝ) : ℝ :=
  (1/(4*π) * ∫ θ : Ray, (∫ x, -⟪J x,A (x-r • (θ:Space)) -
    r • fderiv ℝ A (x-r • (θ:Space)) (θ:Space)⟫) ∂sphereLaw) +
  r/(4*π) * ∫ θ : Ray, (∫ x, ρ x * fieldDiv A (x-r • (θ:Space))) ∂sphereLaw

theorem driven_E (c : Continuous g) (a : ∀ s, ∀ᵐ x, g s x = -injection (J s x))
    (p : 0 ≤ t) (d : ChargeLaw g ρ t) (m : ContDiff ℝ ∞ A) (k : HasCompactSupport A) :
    (∫ x, ⟪readE (forced 0 g t x),A x⟫) =
      ∫ s in (0:ℝ)..t, electricKernel (J s) (ρ s) A (t-s) := by
  let φ : Test := (show HasCompactSupport (injection ∘ A) from
    k.comp_left (map_zero injection)).toSchwartzMap (injection.contDiff.comp m)
  let V := φ.toLp 2 volume
  have v : ∀ᵐ x, V x = injection (A x) := φ.coeFn_toLp (p:=2) (by norm_num) volume
  have iv : reverse V = V := by
    apply Lp.ext
    filter_upwards [v,reverse_ae V] with x h j
    rw [j,h]
    ext i
    fin_cases i <;> simp [parity,injection]
  have e := driven_even c (fun s => positive_current (a s)) iv (schwartz_long φ) p
  have l : (∫ x, ⟪readE (forced 0 g t x),A x⟫) = (inner ℂ (forced 0 g t) V).re := by
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [v] with x i
    rw [i]
    exact (pair_inj _ _).symm
  rw [l,e,← Complex.ofReal_re (r:= (∫ s in (0:ℝ)..t, electricKernel (J s) (ρ s) A (t-s)))]
  congr 1
  rw [← cast_interval]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [cosine_current (a s) v m k,d.long (uIcc_of_le p ▸ hs) φ rfl m k,
    electricKernel,Complex.ofReal_add]

theorem curl_mag (x : Space) (d : DifferentiableAt ℝ A x) :
    curlFull (magnetic ∘ A) x = injection (fieldCurl A x) := by
  simp only [curlFull,Pi.add_apply,curlPart,fderiv_comp x magnetic.differentiableAt d,
    magnetic.fderiv,ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i <;> simp [block,magnetic,injection,coord,fieldCurl,curlOp,coordVec] <;> ring

theorem pair_readB (u : Fiber) (x : Space) :
    (inner ℂ u (magnetic x)).re = ⟪readB u,x⟫ := by
  simp [readB,magnetic,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]

def magneticKernel (J : Space → Space) (A : Space → Space) (r : ℝ) : ℝ :=
  r/(4*π) * ∫ θ : Ray, (∫ x, ⟪J x,fieldCurl A (x-r • (θ:Space))⟫) ∂sphereLaw

theorem driven_B (c : Continuous g) (a : ∀ s, ∀ᵐ x, g s x = -injection (J s x))
    (t : ℝ) (m : ContDiff ℝ 1 A) (k : HasCompactSupport A) :
    (∫ x, ⟪readB (forced 0 g t x),A x⟫) =
      ∫ s in (0:ℝ)..t, magneticKernel (J s) A (t-s) := by
  let f := magnetic ∘ A
  have cf : ContDiff ℝ 1 f := magnetic.contDiff.comp m
  have kf : HasCompactSupport f := k.comp_left (map_zero magnetic)
  have v : MemLp f 2 volume := cf.continuous.memLp_of_hasCompactSupport kf
  have b := curl_reg cf kf
  have w : MemLp (curlFull f) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  let V := v.toLp f
  let W := w.toLp (curlFull f)
  have iv : reverse V = -V := by
    apply Lp.ext
    filter_upwards [reverse_ae V,Lp.coeFn_neg V,v.coeFn_toLp] with x r i j
    rw [r,i,Pi.neg_apply,show V x = f x from j]
    ext l
    fin_cases l <;> simp [parity,f,magnetic]
  have h : Graph V W := classical_graph cf kf v.coeFn_toLp w.coeFn_toLp
  have e := driven_odd c (fun s => positive_current (a s)) iv h t
  have l : (∫ x, ⟪readB (forced 0 g t x),A x⟫) = (inner ℂ (forced 0 g t) V).re := by
    rw [L2.inner_def,← Complex.reCLM_apply,← Complex.reCLM.integral_comp_comm
      (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [v.coeFn_toLp] with x i
    rw [show V x = f x from i]
    exact (pair_readB _ _).symm
  rw [l,e,← Complex.ofReal_re (r:= (∫ s in (0:ℝ)..t, magneticKernel (J s) A (t-s)))]
  congr 1
  rw [← cast_interval]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [signal,magneticKernel,Complex.ofReal_mul,← integral_complex_ofReal,← mul_neg]
  congr 1
  · push_cast; rfl
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with θ
  let y := (t-s) • (θ:Space)
  rw [L2.inner_def,← integral_neg,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [a s,moved_ae y W,(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae
    (show ∀ᵐ x, W x = curlFull (magnetic ∘ A) x from w.coeFn_toLp)] with x i j h
  rw [i,j,h,curl_mag _ (m.differentiable one_ne_zero _),inner_neg_left,neg_neg,pair_electric]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
