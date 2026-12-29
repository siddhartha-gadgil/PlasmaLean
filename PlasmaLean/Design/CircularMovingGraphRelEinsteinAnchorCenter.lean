/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPressure

/-! # Vanishing of the centered pressure residual on a complex strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {K B : Map3} {u t x y r s β m M d : ℝ}

/-- A physical chart for the exterior trace at coincidence, straight in its
own label, with zero poloidal period and the full second pressure drop. -/
theorem center_chart {R z : ℝ → ℝ → ℝ}
    (a : WindingTrace (torusMap R z) B u x r β)
    (b : WindingTrace (torusMap R z) B t y s 0)
    (ps : 0 < s) (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (i : EmbeddedTorus R z) :
    ∃ g : Label, AnalyticOnNhd ℝ g univ ∧ (∀ q : Plane, b.A (g q,q.2) = q.1) ∧
      (∀ q : Plane, g (b.A q,q.2) = q.1) ∧
      Nonempty (MarkedSeed (torusMap R z ∘ relabel g) (b.X ∘ relabel g) y 0) ∧
      absorb (induced (torusMap R z ∘ relabel g) (a.X ∘ relabel g)) (t-u) =
        induced (torusMap R z ∘ relabel g) (b.X ∘ relabel g) := by
  obtain ⟨g,ag,h,k,⟨e⟩⟩ := straight_seed b ps ak i
  refine ⟨g,ag,h,k,⟨⟨e.ak,e.imm,e.kx,e.ku,e.F,e.c,e.af,?_,e.fu,e.vel,e.pot⟩⟩,
    induced_absorb a b (relabel g)⟩
  intro v w
  simp [e.fx]

def ExactOn (S : MetricSheet t m M β) (y d : ℝ) :=
  ∀ z ∈ Newton.strip d, S.H z (z.1,0) = 0 ∧ S.V z (z.1,0) = (y:ℂ)

/-- An exact total-jump trace used as predictor annihilates both complex
residuals on any common regular strip, even at finite pressure. -/
theorem zero (S : MetricSheet t m M β) (seed : MarkedSeed K B y β)
    (eq : absorb S.g t = induced K B) (pot : S.F = seed.F)
    (reg : ∀ z ∈ Newton.strip d, S.f.Good t z (z.1,S.P z) ∧
      DifferentiableAt ℂ S.P z ∧ DifferentiableAt ℂ S.Q z) :
    ExactOn S y d := by
  have h := (rebased S).marked_strip (s := d) seed eq pot (by
    intro z hz
    obtain ⟨ok,p,q⟩ := reg z hz
    rw [Complex.ofReal_zero]
    exact ⟨regular ok,regular ok,p,q⟩)
  intro z hz
  obtain ⟨a,b,_⟩ := (rebased S).coefficients (h z hz)
  rw [(identical S).1] at a
  rw [(identical S).2.1] at b
  simpa [sub_eq_zero] using And.intro a b

theorem flat (S : MetricSheet t m M β) (h : ExactOn S y d) (pd : 0 < d)
    (margin : ∀ z, (z,fderiv ℝ S.F z (1,0)) ∈ S.U.S) :
    S.absolute.AnalyticPeriod y β := by
  have solve (z : Plane) :
      fderiv ℝ S.F z (0,1) = -S.g.H t z (fderiv ℝ S.F z (1,0)) ∧
      S.g.V t z (fderiv ℝ S.F z (1,0)) = y := by
    have pos := margin z
    rw [S.safe] at pos
    have hd : 0 < S.g.disc t z (fderiv ℝ S.F z (1,0)) :=
      (sq_pos_of_pos S.pos).trans_le pos
    obtain ⟨a,b⟩ := ComplexMetric.relative_trace S.ext S.lift t z z.1 0 rfl rfl
      (by simpa using hd)
    obtain ⟨f,v⟩ := h (embedPoint z) (by simp [embedPoint,Newton.strip,pd])
    change S.f.relativeH t S.P S.Q (embedPoint z) (z.1,0) = 0 at f
    change S.f.relativeV t S.P (embedPoint z) (z.1,0) = y at v
    simp only [f,v,Complex.zero_re,Complex.ofReal_re,Prod.mk.eta,zero_add] at a b
    exact ⟨eq_neg_of_add_eq_zero_left a.symm,b.symm⟩
  let G : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 y β :=
    ⟨S.F,Prod.fst,S.c,S.aff.an.contDiff,contDiff_fst,S.aff.fa,S.aff.fu,fun _ _ => rfl,
      fun _ _ => rfl,fun z => by
        rw [hasFDerivAt_fst.fderiv]
        change (1:ℝ) ∈ Icc (1/2) 2
        norm_num,fun z => (solve z).1,fun z => by
        rw [hasFDerivAt_fst.fderiv,(solve z).2]
        change 0 + y*1 = y
        ring⟩
  exact ⟨G,margin,S.aff.an,fun _ _ => analyticAt_fst⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
