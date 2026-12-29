/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftMHD
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyStability

/-! # Uniform finite propagation in both time directions -/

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

namespace Interior.Cone

open Hyperbolic

variable {ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {u : ℝ → Profile ι} {f : Profile ι} {K S : Set Space} {T R C : ℝ}

theorem reverse_solution (h : Solves A f T u) :
    Solves (-A) f T (fun t => u (-t)) := by
  refine ⟨by simpa using h.initial,?_,?_⟩
  · intro t ht x
    have a := h.smooth (-t) (by simpa) x
    exact a.comp (t,x) reverse.contDiff.contDiffAt
  intro t ht x i
  have k : |(-t)| < T := by simpa
  have d : DifferentiableAt ℝ (fun s => u s x i) (-t) :=
    (differentiableAt_pi.mp ((h.smooth _ k x).differentiableAt (by norm_num)) i).comp
      (f := fun s => (s,x)) (-t) (differentiableAt_id.prodMk (differentiableAt_const _))
  have j := d.hasDerivAt.comp t (hasDerivAt_id' t).neg
  change deriv ((fun s => u s x i) ∘ fun s => -s) t = _
  rw [j.deriv,h.system _ k]
  simp [Finset.sum_neg_distrib]

omit [Fintype ι] in
theorem reverse_jets (h : UniformJets u T C) : UniformJets (fun t => u (-t)) T C := by
  constructor
  · intro t ht i w hw x
    exact h.bound _ (by simpa) i w hw x
  intro t ht s hs i w hw x y
  have b := h.lip (-t) (by simpa) (-s) (by simpa) i w hw x y
  rwa [neg_sub_neg,abs_sub_comm s t] at b

/-- A bounded family of solution jets and a fixed initial comparison
radius suffice for a common time in both directions. -/
theorem two_sided (h : Symmetric A ν) (k : IsCompact K) (p : 0 < T) (q : 0 < R)
    (b : 0 < C) :
    ∃ τ ∈ Ioo 0 T, ∀ {f : Profile ι} {u : ℝ → Profile ι} {v : ℝ × Space → ι → ℝ},
      Solves A f T u → UniformJets u T C →
      (∀ z ∈ Icc (-τ) τ ×ˢ K, ContDiffAt ℝ 2 v z) →
      (∀ z ∈ Icc (-τ) τ ×ˢ K, At A v z) →
      ∀ x : Space, closedBall x R ⊆ K → (∀ y ∈ closedBall x R, f y = v (0,y)) →
      ∀ t ∈ Icc (-τ) τ, u t x = v (t,x) := by
  obtain ⟨a,pa,fa⟩ := uniform_cone h k b
  obtain ⟨d,pd,fd⟩ := uniform_cone (backwards h) k b
  let V := max a d
  have pv : 0 ≤ V := pa.trans (le_max_left _ _)
  let τ := min (T/2) (R/(V+1))
  have e : 0 < τ := by unfold τ; positivity
  have j : τ < T := (min_le_left _ _).trans_lt (half_lt_self p)
  have m {c t : ℝ} (pc : 0 ≤ c) (hc : c ≤ V) (ht : t ≤ τ) : c * t < R := by
    have w := (le_div_iff₀ (by positivity : 0 < V+1)).mp (min_le_right (T/2) (R/(V+1)))
    change τ * (V+1) ≤ R at w
    have g := mul_le_mul_of_nonneg_left ht pc
    nlinarith [mul_le_mul_of_nonneg_right hc e.le]
  refine ⟨τ,⟨e,j⟩,?_⟩
  intro f u v sol jets reg atv x sub init t ht
  have l (z) (hz : z ∈ Icc 0 τ ×ˢ K) : z ∈ Icc (-τ) τ ×ˢ K :=
    ⟨⟨(neg_nonpos.mpr e.le).trans hz.1.1,hz.1.2⟩,hz.2⟩
  have r (z) (hz : z ∈ Icc 0 τ ×ˢ K) : reverse z ∈ Icc (-τ) τ ×ˢ K :=
    ⟨⟨neg_le_neg hz.1.2,(neg_nonpos.mpr hz.1.1).trans e.le⟩,hz.2⟩
  rcases le_total 0 t with pt | pt
  · exact fa (v := v) j sol jets (fun z hz => reg _ (l z hz)) (fun z hz => atv _ (l z hz))
      sub init t ⟨pt,ht.2⟩ x (by simpa using m pa (le_max_left _ _) ht.2)
  have g (y) (hy : y ∈ closedBall x R) : f y = (v ∘ reverse) (0,y) := by
    change f y = v (-0,y)
    simpa using init y hy
  have z := fd (v := v ∘ reverse) j (reverse_solution sol) (reverse_jets jets)
    (fun z hz => (reg _ (r z hz)).comp z reverse.contDiff.contDiffAt)
    (fun z hz => backwards_at ((reg _ (r z hz)).differentiableAt (by norm_num)) (atv _ (r z hz)))
    sub g (-t) ⟨neg_nonneg.mpr pt,neg_le.mp ht.1⟩ x
    (by simpa using m pd (le_max_right _ _) (neg_le.mp ht.1))
  change u (- -t) x = v (- -t,x) at z
  simpa using z

end Interior.Cone

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
