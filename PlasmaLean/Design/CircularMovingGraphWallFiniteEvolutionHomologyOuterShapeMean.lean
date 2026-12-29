/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterShapePower

/-! # Mean value inequality with tangential slip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem direction_local {g : ℝ → ℝ × Space} (b : f =ᶠ[𝓝 t] g) :
    direction f t = direction g t := by
  have c : (fun y => (f y).1) =ᶠ[𝓝 t] fun y => (g y).1 :=
    b.mono fun _ h => congrArg Prod.fst h
  have d : (fun y => (f y).2) =ᶠ[𝓝 t] fun y => (g y).2 :=
    b.mono fun _ h => congrArg Prod.snd h
  rw [direction,direction,Outer.Affine.speed,Outer.Affine.speed,c.deriv_eq,d.deriv_eq]

include u

theorem mean (a : Outer.Affine.Comparison (core v.S v.w) W R φ f N)
    (w : Solution v H W μ p q ρ σ γ m I)
    (pr : 0 < r) (h : ∀ i ∈ Icc (0:ℝ) r, i*t ∈ I ∧ Shape v m (i*t) (f (i*t)))
    (k : L * ‖f (r*t)‖^2 ≤ Outer.Affine.potential v H W μ p q γ R f (r*t) -
      Outer.Affine.potential v H W μ p q γ R f 0) :
    ∃ s ∈ Ioo (0:ℝ) r, L * ‖f (r*t)‖^2 ≤
        2*t * transfer Ψ o v μ q γ m (s*t) (f (s*t)) (direction f (s*t)) * r := by
  let g := fun x : ℝ => x*t
  let S := g '' Icc 0 r
  have z : 0 ∈ S := ⟨0,left_mem_Icc.mpr pr.le,zero_mul _⟩
  have j : S ⊆ I := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).1
  have b : IsPreconnected S :=
    isPreconnected_Icc.image _ (continuous_id.mul continuous_const).continuousOn
  have e : ∀ i ∈ S, Shape v m i (f i) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (h x hx).2
  let E := Outer.Affine.potential v H W μ p q γ R f
  let P := fun s => 2*t * transfer Ψ o v μ q γ m (s*t) (f (s*t)) (direction f (s*t))
  have y (s) (hs : s ∈ Icc 0 r) : HasDerivAt (E ∘ g) (P s) s := by
    have q := (rate u a w j b z e (mem_image_of_mem g hs)).comp s
      ((hasDerivAt_id' s).mul_const t)
    convert q using 1
    unfold P g
    ring
  obtain ⟨s,hs,i⟩ := exists_hasDerivAt_eq_slope (E ∘ g) P pr
    (fun _ hx => (y _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => y _ (Ioo_subset_Icc_self hx))
  simp only [Function.comp_apply,g,zero_mul,sub_zero] at i
  exact ⟨s,hs,k.trans_eq ((eq_div_iff pr.ne').mp i).symm⟩

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
