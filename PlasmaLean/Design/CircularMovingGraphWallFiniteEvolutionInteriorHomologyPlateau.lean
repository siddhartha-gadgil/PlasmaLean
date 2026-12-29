/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyWindow

/-! # Exact recovery of the affine flow on a plateau -/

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

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

def data (χ φ : Space → ℝ) (c : ℝ) (B : Space → Space) : Profile MHD.Index :=
  χ • MHD.launch (ramp φ c) B

theorem data_eq (a : χ x = 1) (φ : Space → ℝ) (c : ℝ) (B : Space → Space) :
    data χ φ c B x = MHD.pack 1 (ramp φ c x) (B x) := by
  change χ x • MHD.launch _ _ x = _
  rw [a,one_smul]
  rfl

theorem data_smooth (h : ContDiff ℝ ∞ φ) (o : IsOpen Ω) (s : Side Ω B)
    (a : ContDiff ℝ ∞ χ) (m : tsupport χ ⊆ Ω) (c : ℝ) :
    ContDiff ℝ ∞ (data χ φ c B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases l : x ∈ tsupport χ
  · exact a.contDiffAt.smul (MHD.launch_regular (ramp_smooth h c).contDiffAt
      (MHD.side_analytic o s (m l)).contDiffAt)
  apply (contDiffAt_const (c := (0 : MHD.State))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp l] with y hy
  change χ y • MHD.launch _ _ y = 0
  rw [show χ y = 0 from hy,zero_smul]


open Drift (subtime)

theorem state_initial (k : ℝ) (B : Space → Space) (x : Space) :
    state k B 0 x = MHD.pack 1 (k • x) (B x) := by
  simp [state,radial,flux]

theorem uniform_plateau {V : Set Space}
    (gas : MHD.Gas μ p ρ γ) (a₀ : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ)
    (g₀ : IsCompact K) (e : ∀ x ∈ K, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : K ⊆ Ω)
    (j : IsCompact S) (v : IsOpen V) (sub : S ⊆ V) (m : V ⊆ K)
    (L : ℝ) (pt : 0 < T) (pc : 0 < C) :
    ∃ τ ∈ Ioo 0 T, (∀ w ∈ Icc (-L) L, ∀ t ∈ Icc (-τ) τ, 0 < a w t) ∧
      ∀ {u : ℝ → Profile MHD.Index} {k w : ℝ}, w ∈ Icc (-L) L →
      (∀ x ∈ V, ramp φ k x = w • x) →
      Solves (MHD.matrix μ p ρ γ χ) (data χ φ k B) T u → UniformJets u T C →
      ∀ t ∈ Icc (-τ) τ, ∀ x ∈ S, u t x = state w B t x ∧ (a w t)⁻¹ • x ∈ Ω := by
  obtain ⟨R,pR,hR⟩ := j.exists_cthickening_subset_open v sub
  have g (x) (hx : x ∈ S) := (closedBall_subset_cthickening hx R).trans hR
  obtain ⟨q,pq,hq⟩ := window L g₀ o inc
  obtain ⟨τ,d,f⟩ := Cone.two_sided (MHD.matrix_symm gas a₀ b) g₀ (lt_min pt pq) pR pc
  have mT := min_le_left T q
  have mq := subtime (d.2.le.trans (min_le_right _ _))
  refine ⟨τ,⟨d.1,d.2.trans_le mT⟩,fun _ hw _ ht => (hq _ hw _ (mq ht)).1,?_⟩
  intro u k w hw r sol jets t ht x hx
  have init (y) (hy : y ∈ closedBall x R) :
      data χ φ k B y = Function.uncurry (state w B) (0,y) := by
    have n := g _ hx hy
    change data χ φ k B y = state w B 0 y
    rw [data_eq (e y (m n)),r _ n,state_initial]
  have j (t) (ht : t ∈ Icc (-τ) τ) := hq _ hw t (mq ht)
  have sh (z : ℝ × Space) (hz : z ∈ Icc (-τ) τ ×ˢ K) : (a w z.1)⁻¹ • z.2 ∈ Ω :=
    (j z.1 hz.1).2.2 _ hz.2
  have u' : Solves (MHD.matrix μ p ρ γ χ) (data χ φ k B) (min T q) u :=
    ⟨sol.initial,fun _ h => sol.smooth _ (h.trans_le mT),fun _ h => sol.system _ (h.trans_le mT)⟩
  have b' : UniformJets u (min T q) C := ⟨fun _ h => jets.bound _ (h.trans_le mT),
    fun _ h _ i => jets.lip _ (h.trans_le mT) _ (i.trans_le mT)⟩
  exact ⟨f (v := Function.uncurry (state w B)) u' b'
    (fun z hz => state_regular (j _ hz.1).1 (MHD.side_analytic o s (sh z hz)).contDiffAt)
    (fun z hz => state_at gas (e _ hz.2) (j _ hz.1).1
      (MHD.side_analytic o s (sh z hz)).contDiffAt (s.curl _ (sh z hz)) (j _ hz.1).2.1)
    x ((g x hx).trans m) init t ht,sh (t,x) ⟨ht,m (sub hx)⟩⟩

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
