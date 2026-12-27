/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceFaces

/-! # Blow-up at moving points of the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap

def Far (L : ℕ → ℝ) (y : ℕ → Space) (O : Set Space) :=
  ∀ R : ℝ, ∀ᶠ n in atTop, y n ∉ cthickening R (frontier (Dilation.back (L n) ⁻¹' O))

def Near (L : ℕ → ℝ) (y : ℕ → Space) (O : Set Space) :=
  ∃ (φ : ℕ → ℕ) (c d : ℕ → Space) (z w : Space), StrictMono φ ∧
    y ∘ φ = center (L ∘ φ) c d ∧ (∀ n, c n ∈ frontier O) ∧ z ∈ frontier O ∧
    Tendsto c atTop (𝓝 z) ∧ Tendsto d atTop (𝓝 w)

variable {L : ℕ → ℝ} {y : ℕ → Space} {O : Set Space}

theorem split (p : Tendsto L atTop atTop) (cp : IsCompact (closure O)) :
    Far L y O ∨ Near L y O := by
  by_cases h : Far L y O
  · exact .inl h
  right
  unfold Far at h
  push Not at h
  obtain ⟨R,h⟩ := h
  have q := h.and_eventually (p.eventually (eventually_gt_atTop 0))
  obtain ⟨φ,hφ,j⟩ := extraction_of_frequently_atTop q
  let S := max R 0 + 1
  have g (n : ℕ) : ∃ x ∈ frontier O, y (φ n) - L (φ n) • x ∈ closedBall (0 : Space) S := by
    obtain ⟨a,b⟩ := j n
    obtain ⟨x,m,d⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (show 0 < S by unfold S; positivity)
        (show R < S by unfold S; linarith [le_max_left R 0]) _ a)
    rw [Cuts.frontier_scale b] at m
    refine ⟨Dilation.back (L (φ n)) x,m,?_⟩
    rw [mem_closedBall_zero_iff,Dilation.back,smul_inv_smul₀ b.ne',← dist_eq_norm]
    exact d.le
  choose c m d using g
  let f := fun n => (c n, y (φ n) - L (φ n) • c n)
  have kk : IsCompact (frontier O) := cp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨⟨z,w⟩,k,ψ,hψ,t⟩ := (kk.prod (isCompact_closedBall (0:Space) S)).tendsto_subseq
    (x:=f) (fun n => ⟨m n,d n⟩)
  refine ⟨φ ∘ ψ,c ∘ ψ,fun n => (f (ψ n)).2,z,w,hφ.comp hψ,?_,fun n => m _,k.1,continuous_fst.continuousAt.tendsto.comp t,continuous_snd.continuousAt.tendsto.comp t⟩
  funext n
  simp [center,f]

theorem bounded_or_infinity (y : ℕ → Space) :
    (∃ (φ : ℕ → ℕ) (z : Space), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 z)) ∨
    Tendsto (fun n => ‖y n‖) atTop atTop := by
  by_cases t : Tendsto (fun n => ‖y n‖) atTop atTop
  · exact .inr t
  left
  rw [Filter.tendsto_atTop] at t
  push Not at t
  obtain ⟨R,h⟩ := t
  obtain ⟨z,_,φ,d,e⟩ := (isCompact_closedBall (0:Space) R).tendsto_subseq'
    (x:=y) (h.mono fun _ b => mem_closedBall_zero_iff.mpr b.le)
  exact ⟨φ,z,d,e⟩

theorem choose_side (X : ℕ → Space) (S : Set Space) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ J : Set Space, (J = univ ∨ J = ∅) ∧
      ∀ n x, X (φ n) ∈ S ↔ x ∈ J := by
  by_cases h : ∃ᶠ n in atTop, X n ∈ S
  · obtain ⟨φ,a,b⟩ := extraction_of_frequently_atTop h
    exact ⟨φ,a,univ,.inl rfl,fun n x => iff_of_true (b n) (mem_univ x)⟩
  obtain ⟨φ,a,b⟩ := extraction_of_frequently_atTop (not_frequently.mp h).frequently
  exact ⟨φ,a,∅,.inr rfl,fun n x => iff_of_false (b n) (notMem_empty x)⟩

def reference (L : ℕ → ℝ) (y : ℕ → Space) := fun n => Dilation.back (L n) (y n)

theorem bulk_both {A : Set Space} (h : Far L y A) (g : Far L y O)
    (p : ∀ n, 0 < L n) :
    ∃ (φ : ℕ → ℕ) (I J : Set Space), StrictMono φ ∧
      (I = univ ∨ I = ∅) ∧ (J = univ ∨ J = ∅) ∧
      SideLimit (L ∘ φ) (reference L y ∘ φ) 0 A I ∧
      SideLimit (L ∘ φ) (reference L y ∘ φ) 0 O J := by
  obtain ⟨φ,a,I,b,e⟩ := choose_side (reference L y) A
  obtain ⟨ψ,t,J,m,n⟩ := choose_side (reference L y ∘ φ) O
  let σ := φ ∘ ψ
  have s : StrictMono σ := a.comp t
  have eq : center (L ∘ σ) (reference L y ∘ σ) 0 = y ∘ σ := by
    funext n
    simp [center,reference,Dilation.back,smul_inv_smul₀ (p (σ n)).ne']
  refine ⟨σ,I,J,s,b,m,bulk ?_ ?_,bulk ?_ ?_⟩
  · rw [eq]; exact fun R => s.tendsto_atTop.eventually (h R)
  · rw [eq]; exact .of_forall fun j => e (ψ j)
  · rw [eq]; exact fun R => s.tendsto_atTop.eventually (g R)
  · rw [eq]; exact .of_forall n

theorem reference_center (p : ∀ n, 0 < L n) :
    center L (reference L y) 0 = y := by
  funext n
  simp [center,reference,Dilation.back,smul_inv_smul₀ (p n).ne']

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
