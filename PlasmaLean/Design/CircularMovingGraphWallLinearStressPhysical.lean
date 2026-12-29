/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressVolume
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressDual

/-! # All three physical stress tensors tested on one finite-energy trajectory -/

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

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

include u in
/-- Interiorly supported tests of the gap vanish on the outer plasma face. -/
theorem outside_zero {Z : Space → Space} (h : tsupport Z ⊆ interior (Exterior v W)) :
    Audit.component Ψ o Z = 0 := by
  funext y
  have m : movedPoint Ψ o y ∉ tsupport Z := by
    intro e
    have t := h e
    rw [Exterior,Set.sdiff_eq,interior_inter,interior_compl] at t
    apply t.2
    rw [← u.outer,← Ψ.image_closure,o.closure_core_eq u.ref.oo]
    exact mem_image_of_mem _ (Or.inr (mem_range_self y))
  simp [Audit.component,image_eq_zero_of_notMem_tsupport m]

variable (e : Strain u s) (k : Audit.Labels u s)

/-- Four bounded pressure actions and their identification with the three
L² tensors and normal fluxes. No separate traces of the L² field variations
are assumed. The ambient test in the gap is supported away from the wall. -/
def TensorTraces (x : s.V) (w : Dilation.KineticSpace v) : Prop :=
  let a := Audit.residual u s e k x w
  Pressures i o Ψ W a ∧
  Physical (Core v) v.F (e.B₁ x) (e.d₁ x) (coreField v ρ w) μ (γ*p) ρ a.inner ∧
  Physical (Middle v) v.G (e.B₂ x) (e.d₂ x) (shellField v σ w) μ (γ*q) σ a.middle ∧
  Physical (Exterior v W) (H+v.correction.Y) (e.B₃ x) 0 0 μ 0 0 a.gap

/-- Identification on the generator domain. -/
theorem tensors (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (x : s.V) (w : Dilation.KineticSpace v)
    (law : Tractions i o Ψ W (Audit.residual u s e k x w)) :
    TensorTraces u s e k x w := by
  obtain ⟨core,middle,gap⟩ := tangential u s e k law
  refine ⟨pressures u s e k pm pp pq pg hr hs x w law,
    physical_plasma (WallPath.inner_side v) ?_,
    physical_plasma (WallPath.middle_side u) ?_,physical_gap (WallPath.outer_side u) ?_⟩
  · intro Y c h
    have t := interior_motion u c (show ContDiff ℝ 1 (0 : Space → Space) from contDiff_const)
      h (by simp)
    exact core Y c (funext t.first)
  · intro Y c h
    have t := interior_motion u (show ContDiff ℝ 1 (0 : Space → Space) from contDiff_const)
      c (by simp) h
    exact middle Y c (funext t.inner) (funext t.outer)
  intro Y c h
  exact gap Y c (h.trans (interior_subset.trans sdiff_subset)) (outside_zero u h)

/-- For every temporal test the stress has an L² row divergence and an
order minus one-half boundary traction, with the same two jump equations. -/
theorem time_tensors (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    {x : s.V} {w : Dilation.KineticSpace v} {f : ℝ → s.V} {g : ℝ → Dilation.KineticSpace v}
    (r : Global s.j x w f g) {φ : ℝ → ℝ} (c : ContDiff ℝ 2 φ) (h : HasCompactSupport φ) :
    TensorTraces u s e k (average φ f) (-s.j (average (deriv (deriv φ)) f)) :=
  tensors u s e k pm pp pq pg hr hs _ _ (time_tractions u s e k hr hs r c h)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
