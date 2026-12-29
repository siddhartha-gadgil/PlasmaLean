/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniformTime

/-! # Uniform recovery of rigid motion for a bounded family of speeds -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

variable {L C : ℝ} {Z : Space → ℝ → Profile MHD.Index}

theorem translate_inside (k : IsCompact K) (o : IsOpen Ω) (inc : K ⊆ Ω) (l : 0 < L) :
    ∃ q > (0:ℝ), ∀ w : Space, ‖w‖ ≤ L → ∀ t ∈ Icc (-q) q, ∀ x ∈ K, x - t • w ∈ Ω := by
  obtain ⟨δ,p,e⟩ := k.exists_cthickening_subset_open o inc
  refine ⟨δ/L,by positivity,?_⟩
  intro w hw t ht x hx
  apply e
  apply closedBall_subset_cthickening hx
  rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hw (abs_nonneg t)).trans
    ((le_div_iff₀ l).mp (abs_le.mpr ht))

/-- The comparison speed and the translation speed have separate
bounds. The width of the initial plateau is fixed before either motion
is selected. -/
theorem uniform_plateau {V : Set Space}
    (gas : MHD.Gas μ p ρ γ) (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ)
    (k : IsCompact K) (e : ∀ x ∈ K, χ x = 1)
    (o : IsOpen Ω) (s : Side Ω B) (inc : K ⊆ Ω)
    (j : IsCompact S) (v : IsOpen V) (sub : S ⊆ V) (m : V ⊆ K)
    (l : 0 < L) (pt : 0 < T) (pc : 0 < C) :
    ∃ τ ∈ Ioo 0 T, ∀ {u : ℝ → Profile MHD.Index} {c w : Space}, ‖w‖ ≤ L →
      (∀ x ∈ V, ramp φ c x = w) →
      Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T u → UniformJets u T C →
      ∀ t ∈ Icc (-τ) τ, ∀ x ∈ S, u t x = slide w B t x ∧ x - t • w ∈ Ω := by
  obtain ⟨R,pR,hR⟩ := j.exists_cthickening_subset_open v sub
  have g (x) (hx : x ∈ S) := (closedBall_subset_cthickening hx R).trans hR
  obtain ⟨q,pq,hq⟩ := translate_inside k o inc l
  obtain ⟨τ,d,f⟩ := Cone.two_sided (MHD.matrix_symm gas a b) k (lt_min pt pq) pR pc
  have mT := min_le_left T q
  refine ⟨τ,⟨d.1,d.2.trans_le mT⟩,?_⟩
  intro u c w hw r sol jets t ht x hx
  have init (y) (hy : y ∈ closedBall x R) :
      data χ φ c B y = Function.uncurry (slide w B) (0,y) := by
    have n := g _ hx hy
    change data χ φ c B y = slide w B 0 y
    rw [data_eq (e y (m n)),r _ n,slide,zero_smul,sub_zero]
  have sh (z : ℝ × Space) (hz : z ∈ Icc (-τ) τ ×ˢ K) : z.2 - z.1 • w ∈ Ω :=
    hq w hw _ (subtime (d.2.le.trans (min_le_right _ _)) hz.1) _ hz.2
  have u' : Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) (min T q) u :=
    ⟨sol.initial,fun _ h => sol.smooth _ (h.trans_le mT),fun _ h => sol.system _ (h.trans_le mT)⟩
  have b' : UniformJets u (min T q) C := ⟨fun _ h => jets.bound _ (h.trans_le mT),
    fun _ h _ i => jets.lip _ (h.trans_le mT) _ (i.trans_le mT)⟩
  exact ⟨f (v := Function.uncurry (slide w B)) u' b'
    (fun z hz => slide_regular (MHD.side_analytic o s (sh z hz)).contDiffAt)
    (fun z hz => slide_at (e _ hz.2) (MHD.side_analytic o s (sh z hz)).contDiffAt
      (s.curl _ (sh z hz)) μ p ρ γ)
    x ((g x hx).trans m) init t ht,sh (t,x) ⟨ht,m (sub hx)⟩⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
