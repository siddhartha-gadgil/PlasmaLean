/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteLabels

/-! # Time dependent collar extensions with uniform support -/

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


variable {B : ℝ → Plane → Space} {P : Space → Plane}

theorem CollarLabels.smooth (a : CollarLabels Ψ o Ω P)
    (s : ∀ z, ContDiffAt ℝ 3 (Function.uncurry B) (t,z))
    (b : ∀ᶠ r in 𝓝 t, Single o (B r)) (h : x ∈ Ω) :
    ContDiffAt ℝ 3 (fun w : ℝ × Space => B w.1 (P w.2)) (t,x) := by
  obtain ⟨T,c,d⟩ := a.patch x h
  have k := (s (T x)).comp (t,x) (contDiffAt_fst.prodMk (c.comp _ contDiffAt_snd))
  apply k.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually b,continuousAt_snd.eventually d] with w v i
  exact v _ _ i

theorem time_window {p : ℝ → Prop} (b : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 3 θ ∧ (∀ t, p (θ t)) ∧ θ =ᶠ[𝓝 (0:ℝ)] id := by
  obtain ⟨δ,d,h⟩ := Metric.eventually_nhds_iff.mp b
  obtain ⟨θ,c,e,m⟩ := scalar_clock (half_pos d)
  refine ⟨θ,c.of_le (by norm_num),fun t => h ?_,m⟩
  rw [dist_zero_right,Real.norm_eq_abs]
  exact (e t).trans_lt (half_lt_self d)

include u

theorem lift_path (z : B 0 = 0)
    (b : ∀ᶠ t in 𝓝 (0:ℝ), (∀ y, ContDiffAt ℝ 3 (Function.uncurry B) (t,y)) ∧ Single o (B t)) :
    ∃ X : ℝ → Space → Space, ContDiff ℝ 3 (Function.uncurry X) ∧ X 0 = 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, X t (movedPoint Ψ o y) = B t y := by
  obtain ⟨Ω,P,a⟩ := collar_labels u.reg o
  obtain ⟨θ,c,i,m⟩ := time_window b.eventually_nhds
  have j : frontier (core v.S v.w) ⊆ Ω := by
    rw [← Faces.last u,← u.last]
    exact a.near
  obtain ⟨D,φ,_,l,k⟩ := local_cut u a.op j
  let X := fun t x => φ x • B (θ t) (P x)
  refine ⟨X,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨t,x⟩
    by_cases h : x ∈ tsupport φ
    · have f := a.smooth (B:=B) (t:=θ t) (x:=x) (i t).self_of_nhds.1 ((i t).mono fun _ w => w.2) (k.shell h).1.1
      have q := f.comp (t,x) (f:=fun z : ℝ × Space => (θ z.1,z.2))
        ((c.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
      exact (((k.smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ ∞)).comp contDiff_snd).contDiffAt).smul q
    refine (contDiffAt_const (c:=(0:Space))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      ((isClosed_tsupport φ).isOpen_compl.eventually_mem h)] with w hw
    simp [X,Function.uncurry,image_eq_zero_of_notMem_tsupport hw]
  · funext x
    simp [X,m.self_of_nhds,z]
  filter_upwards [m,b] with t ht r y
  have p : movedPoint Ψ o y ∈ D := l (by rw [← Faces.last u,← u.last]; exact mem_range_self _)
  simp only [X,k.core (subset_closure p),Pi.one_apply,one_smul,ht,id_eq,r.2 _ _ (a.face y)]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
