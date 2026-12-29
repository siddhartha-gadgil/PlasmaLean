/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditWeak

/-! # An intrinsic necessary condition for the form domain -/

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
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- Square summability with the same half-order multiplier used for the
physical normal observables. -/
def Half (i : CurvedFace) (f : Surface) : Prop :=
  Summable (fun k => ‖WallLinear.coefficients i f k‖^2)

def WeakPair (D : Set Space) (B : Space → Space) (X : ShellL2 D)
    (d : L2box D ℝ) (Q : ShellL2 D) : Prop :=
  WeakDiv D X d ∧ WeakFrozen D B X Q

/-- A graph condition in the physical regions alone. The same scalar f is
tested from both sides of the inner face. There is no tangential linkage. -/
def Intrinsic (v : TraceVacuum l j A B G F) (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (ρ σ : ℝ) (w : Dilation.KineticSpace v) : Prop :=
  ∃ (f g : Surface) (d : L2box (Core v) ℝ) (e : L2box (Middle v) ℝ)
    (Q : ShellL2 (Core v)) (R : ShellL2 (Middle v)),
    Half i f ∧ Half o g ∧
    WeakPair (Core v) v.F (coreField v ρ w) d Q ∧
    WeakPair (Middle v) v.G (shellField v σ w) e R ∧
    (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
      green (Core v) (coreField v ρ w) d φ = -heightWork (movedPoint Ψ i) f φ) ∧
    (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
      green (Middle v) (shellField v σ w) e φ =
        heightWork (movedPoint Ψ i) f φ - heightWork (movedPoint Ψ o) g φ)

theorem summable_coeff (h : Heights) {f : Surface} (i : CurvedFace)
    (r : ∀ k, h k = WallLinear.coefficients i f k) : Half i f := by
  have s := lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) h
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,r] at s
  exact s.summable

theorem core_strain (e : Strain u s) (hr : 0 < ρ) (x : s.V) :
    WeakPair (Core v) v.F (coreField v ρ (s.j x)) (e.d₁ x) (e.B₁ x) := by
  induction x using s.dense.induction_on with
  | hp =>
    have c := (coreField v ρ).continuous.comp s.j.continuous
    exact (div_closed v.dom.ci c e.d₁.continuous).inter
      (frozen_closed v.dom.ci v.dom.oi.measurableSet v.coreVac.isOpen v.dom.first
        v.coreVac.contDiffOn c e.B₁.continuous)
  | ih a =>
    rw [s.lift,core_mass hr,e.eq₄,e.eq₁]
    exact ⟨div_smooth v.dom.ci (valid a).cx,
      frozen_smooth v.dom.ci v.dom.oi.measurableSet v.coreVac.isOpen v.dom.first
        v.coreVac.contDiffOn (valid a).cx⟩

theorem shell_strain (e : Strain u s) (hs : 0 < σ) (x : s.V) :
    WeakPair (Middle v) v.G (shellField v σ (s.j x)) (e.d₂ x) (e.B₂ x) := by
  have md : MeasurableSet (Middle v) := v.dom.oo.measurableSet.diff v.dom.oi.measurableSet
  have sub := (inc_middle v).trans v.dom.middle
  induction x using s.dense.induction_on with
  | hp =>
    have c := (shellField v σ).continuous.comp s.j.continuous
    exact (div_closed (cp_middle v) c e.d₂.continuous).inter
      (frozen_closed (cp_middle v) md v.shellVac.isOpen sub
        v.shellVac.contDiffOn c e.B₂.continuous)
  | ih a =>
    rw [s.lift,shell_mass hs,e.eq₅,e.eq₂]
    exact ⟨div_smooth (cp_middle v) (valid a).cy,
      frozen_smooth (cp_middle v) md v.shellVac.isOpen sub
        v.shellVac.contDiffOn (valid a).cy⟩

theorem domain_necessary (r : Evolution u s) (m : 0 < μ) (g : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    Set.range s.j ⊆ {w | Intrinsic v i o Ψ ρ σ w} := by
  obtain ⟨k,h⟩ := identification u s r m g hr hs
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,b,d⟩ := h x
  exact ⟨k.f x,k.g x,r.strain.d₁ x,r.strain.d₂ x,r.strain.B₁ x,r.strain.B₂ x,
    summable_coeff (r.normal.h x) i (fun m => (d m).1),
    summable_coeff (r.normal.g x) o (fun m => (d m).2),
    core_strain u s r.strain hr x,shell_strain u s r.strain hs x,a,b⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
