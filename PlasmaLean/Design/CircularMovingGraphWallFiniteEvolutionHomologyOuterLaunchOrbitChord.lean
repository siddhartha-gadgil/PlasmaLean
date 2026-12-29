/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitPeak

/-! # Every supporting function is convex along the full affine orbit -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


/-- Convexity written without denominators. -/
def Chords (f : ℝ → ℝ) :=
  ∀ a b c : ℝ, a < b → b < c →
    (c-a) * f b ≤ (c-b) * f a + (b-a) * f c

section Scalar

variable {f : ℝ → ℝ}

theorem chords_of_peak (w : ∀ (p q : ℝ → ℝ) (κ : ℝ), 0 < κ →
    (∀ t, HasDerivAt p (q t) t) → (∀ t, HasDerivAt q κ t) →
    ∀ a c, a < c → f a + p a ≤ 0 → f c + p c ≤ 0 →
    ∀ b ∈ Icc a c, f b + p b ≤ 0) : Chords f := by
  intro a b c j l
  by_contra! y
  have h := j.trans l
  let A := (f a - f c) / (c-a)
  have α : A * (c-a) = f a - f c := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have β : 0 < f b + (A * (b-a) - f a) := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr h).le
    linarith only [y,congrArg (fun z => z * (b-a)) α]
  let p := fun ε t : ℝ => A * (t-a) - f a + ε * ((t-a) * (t-c))
  let q := fun ε t : ℝ => A + ε * ((t-c) + (t-a))
  have z : ContinuousAt (fun ε => f b + p ε b) 0 := by unfold p; fun_prop
  have g := z.eventually (lt_mem_nhds (show 0 < f b + p 0 b by simpa [p] using β))
  obtain ⟨ε,u,v⟩ := (g.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) |>.and
    self_mem_nhdsWithin).exists
  have i : 0 < ε := v
  apply (not_le_of_gt u)
  apply w (p ε) (q ε) (2*ε) (by positivity) _ _ a c h _ _ b ⟨j.le,l.le⟩
  · intro t
    have y := (hasDerivAt_id' t).sub_const a
    have h := (hasDerivAt_id' t).sub_const c
    simpa [p,q] using! (((y.const_mul A).sub_const (f a)).add ((y.mul h).const_mul ε))
  · intro t
    have y := (hasDerivAt_id' t).sub_const a
    have h := (hasDerivAt_id' t).sub_const c
    convert (((h.add y).const_mul ε).const_add A) using 1
    ring
  · simp [p]
  simp [p,α]

end Scalar

include u

theorem orbit_chords (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : AffineGroup R) (g : SurfaceHistory v m R) (n : Space) :
    Chords (altitude (frontier (core v.S v.w)) R n) := by
  apply chords_of_peak
  intro p q κ i d e v₀ v₁ t f j b hb
  obtain ⟨k,l⟩ := compact_face u
  obtain ⟨y,hy,o⟩ := altitude_max k l R n b
  rw [o]
  let F := fun z : ℝ × Space => ⟪n,R z.1 z.2⟫ + p z.1
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  have d₀ : Continuous F :=
    (continuous_const.inner c.regular.continuous).add (cp.comp continuous_fst)
  obtain ⟨⟨s,x⟩,⟨s₀,hx⟩,w⟩ := (isCompact_Icc.prod k).exists_isMaxOn
    (⟨(b,y),hb,hy⟩) d₀.continuousOn
  have h₀ : F (b,y) ≤ F (s,x) := w (show (b,y) ∈ _ from ⟨hb,hy⟩)
  refine h₀.trans ?_
  have e₀ (z : ℝ) : F (z,x) ≤ altitude (frontier (core v.S v.w)) R n z + p z :=
    add_le_add_left (le_altitude k hx R n z) _
  change s ∈ Icc v₀ v₁ at s₀
  rcases s₀.1.eq_or_lt with u₀|u₀
  · exact u₀ ▸ (e₀ v₀).trans f
  rcases s₀.2.eq_or_lt with u₁|u₁
  · exact u₁.symm ▸ (e₀ v₁).trans j
  exfalso
  apply (not_le_of_gt i)
  apply orbit_peak (n:=n) u a h r hm c g d (e s) hx
  filter_upwards [Icc_mem_nhds u₀ u₁] with t ht z hz
  exact w (show (t,z) ∈ _ from ⟨ht,hz⟩)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
