/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationInterior

/-! # Time dilation for the classical interior equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space} {x : Space}

def pullTime {E : Type*} (a : ℝ) (Z : ℝ → Space → E) : ℝ → Space → E :=
  fun t => Z (a*t)

def pullVelocity (a : ℝ) (X : ℝ → Space → Space) : ℝ → Space → Space :=
  fun t => a • X (a*t)

/-- A constant change of velocity units scales spatial divergence pointwise. -/
theorem div_const_smul (a : ℝ) (V : Space → Space) (x : Space) :
    fieldDiv (a • V) x = a * fieldDiv V x := by
  rw [fieldDiv,fieldDiv,fderiv_const_smul_field,divOp,divOp,Finset.mul_sum]
  rfl

private def clockMap (a : ℝ) : ℝ × Space →L[ℝ] ℝ × Space :=
  (a • ContinuousLinearMap.fst ℝ ℝ Space).prod (ContinuousLinearMap.snd ℝ ℝ Space)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : ℝ → Space → E}

private theorem diff_pullTime (h : DifferentiableAt ℝ (Function.uncurry Z) (a*t,x)) :
    DifferentiableAt ℝ (Function.uncurry (pullTime a Z)) (t,x) :=
  DifferentiableAt.comp (g := Function.uncurry Z) (t,x) h (clockMap a).differentiableAt

theorem advect_pullTime (h : DifferentiableAt ℝ (Function.uncurry Z) (a*t,x))
    (X : ℝ → Space → Space) :
    advect (pullVelocity a X) (pullTime a Z) t x = a • advect X Z (a*t) x := by
  have der := (h.hasFDerivAt.comp (t,x) (clockMap a).hasFDerivAt).fderiv
  have direction : clockMap a (1,pullVelocity a X t x) = a • ((1:ℝ),X (a*t) x) := by
    change (a * 1,a • X (a*t) x) = (a * 1,a • X (a*t) x)
    rfl
  change (fderiv ℝ (Function.uncurry Z ∘ clockMap a) (t,x)) _ = _
  rw [der,ContinuousLinearMap.comp_apply,direction,map_smul]
  rfl

end

theorem advect_pullVelocity (h : DifferentiableAt ℝ (Function.uncurry X) (a*t,x)) :
    advect (pullVelocity a X) (pullVelocity a X) t x = a^2 • advect X X (a*t) x := by
  have e : Function.uncurry (pullVelocity a X) = a • Function.uncurry (pullTime a X) := rfl
  rw [advect,e,fderiv_const_smul_field]
  change a • advect (pullVelocity a X) (pullTime a X) t x = _
  rw [advect_pullTime h,smul_smul,sq]

theorem Follows.dilate (h : Follows Ω I P X) (inc : MapsTo (fun t => a*t) I' I) :
    Follows Ω I' (Evolution.dilate a P) (pullVelocity a X) := by
  intro t ht x hx
  rw [velocity_dilate,Pi.smul_apply,h _ (inc ht) x hx]
  rfl

/-- Density relative to its reference value, pressure and magnetic field
are pulled in time. The velocity gains a factor of `a`, and the reference
density is divided by its square. All three evolution laws are retained. -/
theorem System.dilate (s : System Ω I B μ p ρ γ n X L) (ha : a ≠ 0)
    (inc : MapsTo (fun t => a*t) I' I) :
    System Ω I' B μ p (ρ/a^2) γ (pullTime a n) (pullVelocity a X) (pullTime a L) := by
  refine ⟨?_,fun _ ht _ hx => diff_pullTime (s.dn _ (inc ht) _ hx),
    fun _ ht _ hx => (diff_pullTime (s.du _ (inc ht) _ hx)).const_smul a,
    fun _ ht _ hx => diff_pullTime (s.dg _ (inc ht) _ hx),
    fun _ ht => s.pressure _ (inc ht), fun _ ht => s.flux _ (inc ht),
    fun _ ht => s.div _ (inc ht),?_,?_,?_⟩
  · simpa only [pullTime,mul_zero] using s.initial
  · intro t ht x hx
    rw [advect_pullTime (s.dn _ (inc ht) _ hx),s.mass _ (inc ht) _ hx,
      pullTime,pullVelocity,div_const_smul,smul_eq_mul]
    ring
  · intro t ht x hx
    rw [advect_pullTime (s.dg _ (inc ht) _ hx),s.induction _ (inc ht) _ hx,
      pullTime,pullVelocity,div_const_smul,fderiv_const_smul_field,smul_sub,smul_smul]
    rfl
  · intro t ht x hx
    rw [advect_pullVelocity (s.du _ (inc ht) _ hx),pullTime,pullTime,
      smul_smul,show μ*(ρ/a^2)*n (a*t) x*a^2 = μ*ρ*n (a*t) x by field_simp]
    exact s.momentum _ (inc ht) _ hx

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
