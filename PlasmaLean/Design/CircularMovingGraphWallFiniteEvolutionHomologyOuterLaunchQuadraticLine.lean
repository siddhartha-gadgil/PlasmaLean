/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticAverage

/-! # One closed angular direction visits two distinct normal patches from every label -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

theorem wrap (x : ℝ) : ∃ (r : ℝ) (m : ℤ), 0 ≤ r ∧ r < 2*π ∧ r = x + 2*π*m := by
  let a := x/(2*π)
  have p := Real.two_pi_pos
  refine ⟨2*π*Int.fract a,-⌊a⌋,mul_nonneg p.le (Int.fract_nonneg _),?_,?_⟩
  · exact mul_lt_of_lt_one_right p (Int.fract_lt_one _)
  have q := congrArg (fun t => (2*π)*t) (Int.fract_add_floor a)
  rw [mul_add,show 2*π*a = x by unfold a; field_simp] at q
  rw [Int.cast_neg,mul_neg,← q]
  ring

/-- A closed helix with suitable winding meets any prescribed horizontal
interval in angle space, from any initial point. -/
theorem hit {δ : ℝ} {m : ℕ} (l : 1 ≤ (m:ℝ)) (k : 2*π/(m:ℝ) < δ)
    (z y : Plane) :
    ∃ t ∈ Icc (0:ℝ) (4*π), ∃ r ∈ Ico (0:ℝ) δ, ∃ i j : ℤ,
      z+t • ((1,(m:ℝ)) : Plane) = (y.1+r,y.2)+(2*π*i,2*π*j) := by
  obtain ⟨a,i,b,c,q⟩ := wrap (y.1-z.1)
  obtain ⟨d,j,u,w,x⟩ := wrap (y.2-z.2-(m:ℝ)*a)
  have p : 0 < (m:ℝ) := zero_lt_one.trans_le l
  have n : 0 ≤ d/(m:ℝ) := div_nonneg u p.le
  have h := div_lt_div_of_pos_right w p
  refine ⟨a+d/(m:ℝ),⟨add_nonneg b n,?_⟩,_,⟨n,h.trans k⟩,i,j,?_⟩
  · linarith [div_le_self u l]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linarith
  rw [add_mul,div_mul_cancel₀ _ p.ne']
  linarith

variable {N : Plane → Space}

theorem helix (a : Continuous N) (b : ∃ x y, N x ≠ N y)
    (d : ∀ z (m n : ℤ), N (z+(2*π*m,2*π*n)) = N z) :
    ∃ e : Plane, ∀ z, N (z+(4*π) • e) = N z ∧
      ∃ t ∈ Icc (0:ℝ) (4*π), N (z+t • e) ≠ N z := by
  obtain ⟨x,y,q⟩ := b
  let f := fun z : Plane => N (x.1+z.1,x.2)
  let g := fun z : Plane => N (y.1+z.2,y.2)
  have k : ∀ᶠ z in 𝓝 (0:Plane), f z ≠ g z :=
    by
      have c : Continuous (f-g) := by unfold f g; fun_prop
      have l : (f-g) 0 ≠ 0 := sub_ne_zero.mpr (by simpa [f,g] using q)
      filter_upwards [c.continuousAt.eventually_ne l] with z hz
      exact ne_of_apply_ne (fun w => w - g z) (by simpa using hz)
  obtain ⟨δ,p,u⟩ := Metric.eventually_nhds_iff.mp k
  obtain ⟨m,r⟩ := exists_nat_gt (max (2*π/δ) 1)
  have i : 1 ≤ (m:ℝ) := (le_max_right _ _).trans r.le
  have j : 2*π/(m:ℝ) < δ :=
    (div_lt_iff₀ (zero_lt_one.trans_le i)).mpr (by
      rw [mul_comm δ]
      exact (div_lt_iff₀ p).mp ((le_max_left _ _).trans_lt r))
  refine ⟨(1,m),fun z => ⟨?_,?_⟩⟩
  · convert d z 2 (2*m) using 2
    ext <;> simp <;> ring
  obtain ⟨t,ht,v,hv,m₁,n₁,e₁⟩ := hit i j z x
  obtain ⟨s,hs,w,hw,m₂,n₂,e₂⟩ := hit i j z y
  have h := u (y:=(v,w)) (by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hv.1,abs_of_nonneg hw.1]
    exact max_lt hv.2 hw.2)
  by_contra! l
  have c := l t ht
  have w := l s hs
  rw [e₁,d] at c
  rw [e₂,d] at w
  exact h (c.trans w.symm)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
