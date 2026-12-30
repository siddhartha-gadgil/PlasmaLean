/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewCommon
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewEnergy
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewRigid
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMinimum

/-! # The finite comparison for arbitrary fixed smooth cutoffs -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

open Reduced

/-- Equality data expressed without any condition on the chosen chart. -/
structure Initial (r : Trial v W γ) (f g : Label) : Prop where
  inner : f = 0
  outer : g = 0
  coreField : r.X =ᵐ[volume.restrict (core v.R v.z)] 0
  shellField : r.Y =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] 0
  gapField : r.Z =ᵐ[volume.restrict (W \ core v.S v.w)] 0
  coreDensity : r.n =ᵐ[volume.restrict (core v.R v.z)] (fun _ => 1)
  shellDensity : r.m =ᵐ[volume.restrict (core v.S v.w \ core v.R v.z)] (fun _ => 1)

/-- The energy inequality, the sharp bound after subtracting the vacuum
minimizer, the full equality statement, and transfer from any other lift all
hold at one threshold. Only the transfer uses global solenoidality. -/
structure Comparison (v : TraceVacuum l j A M G F) (H : Space → Space)
    (μ p q : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space) (C : ℝ)
    (f g : Label) (V : Space → Space) (Φ : Space ≃ₜ Space) : Prop where
  lift : Motion i o Ψ W f g V Φ
  minimum : TrialBound v H V μ p q W f g i o C
  density : Sharp v H V μ p q W f g i o C Φ
  equality : ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
    (r.changeEnergy H V μ p q = 0 ↔ Initial r f g) ∧
    (r.changeEnergy H V μ p q = 0 → Φ = Homeomorph.refl _ ∧ AtRest H r f g Φ)
  other : GlobalMagnetic (v.field H) →
    ∀ X χ, Motion i o Ψ W f g X χ →
      ∀ γ > (1:ℝ), ∀ r : Trial v W γ,
        (∃ s : Trial v W γ, SameTrial H μ p q X V χ Φ r s) ∧
        0 ≤ r.changeEnergy H X μ p q ∧
        (r.changeEnergy H X μ p q = 0 → AtRest H r f g χ)

theorem comparison (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pq : q < p) (qq : 0 < q)
    (hf : Fourth f) (hg : Fourth g) (w : Motion i o Ψ W f g V Φ)
    (z : f = 0 → g = 0 → V = 0) (hb : TrialBound v H V μ p q W f g i o C) :
    Comparison v H μ p q i o Ψ W C f g V Φ := by
  have eq (γ) (pg : 1 < γ) (r : Trial v W γ) (e : r.changeEnergy H V μ p q = 0) :=
    rigid u pm (qq.trans pq) qq hf hg w z hb r pg e.le
  refine ⟨w,hb,sharp u pm.le pq.le qq.le w hb,?_,?_⟩
  · intro γ pg r
    refine ⟨⟨fun e => ?_,fun a => ?_⟩,fun e => ?_⟩
    · have s := eq γ pg r e
      exact ⟨s.inner,s.outer,s.coreField,s.shellField,s.gapField,s.coreDensity,s.shellDensity⟩
    · have d := z a.inner a.outer
      have i : Φ = Homeomorph.refl _ := by
        ext1 x
        simp only [w.map.chart,d,Pi.zero_apply,add_zero,Homeomorph.refl_apply,id_eq]
      exact Unchanged.attains (Φ := Φ) (f := f) (g := g)
        ⟨a.inner,a.outer,d,i,a.coreField,a.shellField,a.gapField,a.coreDensity,a.shellDensity⟩ H μ p q
    · have s := eq γ pg r e
      obtain ⟨m,n,o,u,v⟩ := s.physical H
      exact ⟨s.chart,s.inner,s.outer,m,n,o,u,v⟩
  intro globalB X χ wx γ pg r
  obtain ⟨s,same⟩ := free_transfer u wx w globalB r
  refine ⟨⟨s,same⟩,?_,fun e => same.rest (eq γ pg s (same.energy.symm.trans e))⟩
  obtain ⟨m,j,_,d⟩ := hb γ pg s
  have a := add_nonneg (weightedRow_nonneg i f) (weightedRow_nonneg o g)
  rw [same.energy]
  linarith only [m,j,a,d]

/-- Arbitrary smooth cutoffs are fixed before the graph sizes, exponent and
trial data. The heights only require a finite absolute fourth Fourier moment. -/
theorem Bands.finite (a : Bands Ψ i o W) (χ ψ : ℝ → ℝ)
    (w : Window a.first.width χ) (z : Window a.second.width ψ)
    (u : WallData v H μ p q b i o U J D W Ψ C)
    (pm : 0 < μ) (pq : q < p) (qq : 0 < q) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      size 4 f + size 4 g ≤ δ →
      let V := (a.choose χ ψ w z).lift (f,g)
      ∃ Φ, Size V ε ∧ Comparison v H μ p q i o Ψ W C f g V Φ := by
  intro ε pe
  let t := a.choose χ ψ w z
  obtain ⟨δ,pd,small⟩ := t.trial u pm.le (qq.trans pq).le qq.le pe
  refine ⟨δ,pd,fun f g hf hg hs => ?_⟩
  obtain ⟨Φ,h,_,sz,hb⟩ := small f g hf hg hs
  refine ⟨Φ,sz,comparison u pm pq qq hf hg h ?_ hb⟩
  rintro rfl rfl
  exact map_zero t.lift

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
