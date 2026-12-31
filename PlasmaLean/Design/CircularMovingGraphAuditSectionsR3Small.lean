/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSectionsR3Annulus

/-! # Analytic invariant sections on every sufficiently small annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace SectionAudit
open Metric

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ}
  {e : OpenPartialHomeomorph Plane Plane} {E : ℝ → Plane → Plane}

/-- The lifted family in the normalization with ellipse semiaxes √11 and 1. -/
def family (τ B : ℝ) (E : ℝ → Plane → Plane) (s : ℝ) :=
  twistStep τ (s/B) (E (s/B))

/-- The positive angular derivative and strict location in the annulus are
retained by the analytic parametrization. All the claims use the same curve. -/
def Curve (F : Flow p (2*π)) (e : OpenPartialHomeomorph Plane Plane)
    (s : ℝ) (T : Plane → Plane) (X : ℝ → Plane) (ϖ : ℝ) : Prop :=
  AnalyticOnNhd ℝ X univ ∧
    (∀ t, (X t).2 ∈ Ioo 1 5) ∧
    (∀ t, X (t+2*π) = X t + (2*π,0)) ∧
    (∀ t, 0 < deriv (fun y => (X y).1) t) ∧
    (∀ t, T (X t) = X (t+ϖ)) ∧ Disk F (place e s ∘ X) ∧
    (∀ t, (X t).2 ∈ Icc (3/2:ℝ) (9/2)) ∧
    (∀ t, deriv (fun y => (X y).1) t ∈ Icc (1/2:ℝ) (3/2))

theorem Chart.curves (c : Chart F A B τ e E)
    (a : 0 < A) (b : 0 < B) (ab : A*B = 2) (hb : (3-5/2)*A/omega=B) (ht : τ ≠ 0) :
    ∃ s₀ > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) s₀,
      Annulus F e (τ/B^2) s (family τ B E s) ∧
      ∃ (X : ℝ → Plane) (ϖ : ℝ), Curve F e s (family τ B E s) X ϖ ∧
        |ϖ - 2*π*omega| ≤ 4 * |τ/B^2| * s^2 ∧
        ∀ j : ℕ, 0 < j → ∀ k : ℤ, |τ/B^2|/(8*π^2)*s^2/j ≤
          |(j:ℝ)*ϖ/(2*π)-k| := by
  have small := (c.ready.and (c.disks a b ab)).filter_mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨δ,hδ,g⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp small
  refine ⟨δ*B,mul_pos hδ b,?_⟩
  intro s hs
  have pos := div_pos hs.1 b
  obtain ⟨⟨near,⟨r,hf⟩,wide,⟨Z,l,_,le⟩⟩,disk⟩ :=
    g (show s/B ∈ Ioo (0:ℝ) δ from ⟨pos,(div_lt_iff₀ b).mpr hs.2⟩)
  have inp : CircleInput τ (s/B) r (E (s/B)) := by
    rw [← le]
    exact ⟨ht,pos.ne',hf,l.sm,l.meets,l.error_analytic a b ht pos.ne',l.finite r hf⟩
  have an : ∃ G : InvariantGraph τ (s/B) r (E (s/B)), AnalyticOnNhd ℝ G.X univ := by
    rw [← le]
    exact analytic_graph l a b ht pos.ne' hf near
  obtain ⟨G,ag⟩ := an
  have f := frequency (frequency_scale hf)
  rw [← shift_scale] at f
  refine ⟨wide.annulus a b ab hb inp,G.X,shift τ (s/B) r,?_,f⟩
  refine ⟨ag,G.interior hf,?_,fun t => lt_of_lt_of_le (by norm_num) (G.slope t).1,
    G.equation,?_,G.action hf,G.slope⟩
  · intro t
    simp [InvariantGraph.X,G.degree,G.periodic t]
  rw [place_eq e hb b]
  exact disk r hf G

end SectionAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
