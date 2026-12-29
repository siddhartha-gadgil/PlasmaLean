/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticFlat

/-! # Extending a flat transverse column without changing the interior launch -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {B : ℝ → Plane → Space} {S : ℝ → Space ≃ₜ Space} {Y₀ : ℝ → Space → Space}


structure ColumnCorrection (o : CurvedFace) (B : ℝ → Plane → Space) : Prop where
  smooth : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry B) (t,z)) ∧ Single o (B t)
  flat : ∀ z, Two (fun t => B t z) 0 0 0

structure Extension (Ψ : Space ≃ₜ Space) (o : CurvedFace) (L : Set Space)
    (B : ℝ → Plane → Space) (Y : ℝ → Space → Space) : Prop where
  regular : ContDiff ℝ 3 (Function.uncurry Y)
  support : ∃ K, IsCompact K ∧ K ⊆ L ∧ ∀ t, tsupport (Y t) ⊆ K
  flat : ∀ x, Two (fun t => Y t x) 0 0 0
  sheet : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, Y t (movedPoint Ψ o z) = 0 ∧
    fderiv ℝ (Y t) (movedPoint Ψ o z) =
      InnerProductSpace.rankOne ℝ (B t z) (movedNormal Ψ o z)

include u

theorem ColumnCorrection.extend (h : ColumnCorrection o B)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ Y, Extension Ψ o (shellCollar u Ω) B Y := by
  obtain ⟨O,L,r⟩ := collar_labels u.reg o
  have m : frontier (core v.S v.w) ⊆ O := by
    rw [← Faces.last u,← u.last]
    exact r.near
  obtain ⟨D,χ,c,l,k⟩ := local_cut u (a.inter r.op) (subset_inter b m)
  obtain ⟨s,j,_,_,e⟩ := u.reg.defining o isClosed_empty (empty_disjoint _)
  obtain ⟨θ,d,i,q⟩ := time_window h.smooth.eventually_nhds
  let X := fun t x => χ x • B (θ t) (L x)
  have f : ContDiff ℝ 3 (Function.uncurry X) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t,x⟩
    by_cases v : x ∈ tsupport χ
    · have g := r.smooth (B:=B) (t:=θ t) (x:=x) (i t).self_of_nhds.1
        ((i t).mono fun _ w => w.2) (k.shell v).1.1.2
      have y := g.comp (t,x) (f:=fun z : ℝ × Space => (θ z.1,z.2))
        ((d.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
      exact (((k.smooth.of_le (by norm_num : (3:ℕ∞ω) ≤ ∞)).comp contDiff_snd).contDiffAt).smul y
    refine (contDiffAt_const (c:=(0:Space))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      ((isClosed_tsupport χ).isOpen_compl.eventually_mem v)] with w hw
    simp [X,Function.uncurry,image_eq_zero_of_notMem_tsupport hw]
  let Y := fun t => s • X t
  refine ⟨Y,(((j.of_le (by norm_num)).comp contDiff_snd).smul f),
    ⟨_,k.compact,?_,?_⟩,?_,?_⟩
  · intro x hx
    have y := k.shell hx
    exact ⟨⟨y.1.1.1,y.1.2⟩,y.2⟩
  · intro t
    exact (tsupport_smul_subset_right s (X t)).trans
      (tsupport_smul_subset_left χ (B (θ t) ∘ L))
  · intro x
    have v : Two (fun t => B (θ t) (L x)) 0 0 0 :=
      (h.flat (L x)).congr (q.mono fun _ v => congrArg (fun t => B t (L x)) v)
    exact (Two.constant (s x)).flat_right ((Two.constant (χ x)).flat_right v)
  filter_upwards [h.smooth,q] with t g v z
  have p : movedPoint Ψ o z ∈ D :=
    l (by rw [← Faces.last u,← u.last]; exact mem_range_self _)
  have w : X t (movedPoint Ψ o z) = B t z := by
    simp only [X,k.core (subset_closure p),Pi.one_apply,one_smul,v,id_eq,g.2 _ _ (r.face z)]
  have n : ContDiff ℝ 3 (X t) := f.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨by simp [Y,(e z).1],?_⟩
  rw [show Y t = s • X t from rfl,fderiv_smul (j.differentiable (by norm_num) _)
    (n.differentiable (by norm_num) _),(e z).1,zero_smul,zero_add,w]
  ext1 x
  rw [ContinuousLinearMap.smulRight_apply,InnerProductSpace.rankOne_apply,
    ← inner_gradient_left,(e z).2]

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
