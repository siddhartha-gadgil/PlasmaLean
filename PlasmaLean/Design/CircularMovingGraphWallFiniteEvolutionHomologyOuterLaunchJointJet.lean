/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointOrbit

/-! # Partial angular jets of an operator-valued action -/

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

open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



namespace JointOrbit

theorem second_at {F : Plane → E} {p : Plane} {i n : ℕ}
    (a : ContDiffAt ℝ (↑(n+i)) F p) :
    ContDiffAt ℝ (↑n) (fun q : Plane => iteratedDeriv i (fun s => F (q.1,s)) q.2) p := by
  induction i generalizing n with
  | zero => simpa using a
  | succ i ih =>
    have j := ih (n:=n+1) (by rwa [show n + 1 + i = n + i.succ by omega])
    let H := fun q : Plane => fun s => iteratedDeriv i (fun t => F (q.1,t)) s
    have u : ContDiffAt ℝ (↑(n+1:ℕ)) (Function.uncurry H) (p,p.2) :=
      j.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h := u.fderiv (f:=H) (g:=Prod.snd) (x₀:=p) (m:=n) contDiffAt_snd (by simp)
    simp only [iteratedDeriv_succ]
    exact h.clm_apply (contDiffAt_const (c:=(1:ℝ)))

theorem trig (w A B : ℝ) :
    iteratedDeriv 10 (fun t => A * cos (w*t) - B * sin (w*t)) 0 = -(A * w^10) := by
  have c : ContDiff ℝ (↑(10:ℕ)) (fun t => cos (w*t)) := by fun_prop
  have s : ContDiff ℝ (↑(10:ℕ)) (fun t => sin (w*t)) := by fun_prop
  change iteratedDeriv 10 ((fun t => A * cos (w*t)) - (fun t => B * sin (w*t))) 0 = _
  have dc : ContDiff ℝ (↑(10:ℕ)) cos := by fun_prop
  have ds : ContDiff ℝ (↑(10:ℕ)) sin := by fun_prop
  rw [iteratedDeriv_sub (contDiffAt_const.mul c.contDiffAt) (contDiffAt_const.mul s.contDiffAt),
    iteratedDeriv_const_mul A c.contDiffAt,iteratedDeriv_const_mul B s.contDiffAt,
    iteratedDeriv_comp_const_mul dc,iteratedDeriv_comp_const_mul ds]
  have a : iteratedDeriv 10 cos = (-1)^5 * cos := iteratedDeriv_even_cos 5
  have b : iteratedDeriv 10 sin = (-1)^5 * sin := iteratedDeriv_even_sin 5
  rw [a,b]
  norm_num



theorem jet (a : JointOrbit M L) (e : Plane) :
    ∃ A : ℝ → E →L[ℝ] ℝ, ContDiffAt ℝ 3 A 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, A t (M (probe k)) = -(L t (probe k) * angularRate k e ^ 10) := by
  obtain ⟨F,c,d⟩ := a.orbit e
  let A := fun t : ℝ => iteratedDeriv 10 (fun s => F (t,s)) 0
  have h := second_at (n:=3) (i:=10) c
  have m : ContDiffAt ℝ 3 A 0 := h.comp (f:=fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  change ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), _ at d
  rw [nhds_prod_eq] at d
  have j : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨A,m,?_⟩
  filter_upwards [a.linear,d.curry,j.eventually (c.eventually (by simp))] with t l w r k
  let T := ContinuousLinearMap.apply ℝ ℝ (M (probe k))
  have n : ContDiffAt ℝ 13 (fun s : ℝ => F (t,s)) 0 :=
    r.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have z : (fun s => L t (probe k) * cos (angularRate k e * s) -
      L t (probe (-k)) * sin (angularRate k e * s)) =ᶠ[𝓝 (0:ℝ)]
      (⇑T ∘ fun s => F (t,s)) := by
    filter_upwards [w] with s q
    rw [← l.translate]
    exact q _ (probe_smooth k) (probe_periodic k)
  rw [← trig,z.iteratedDeriv_eq 10,iteratedDeriv,
    T.iteratedFDeriv_comp_left n (by norm_num)]
  rfl

end JointOrbit

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
