/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterFlux

/-! # Closed vacuum moments under relabeling of the moving interface -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {Φ χ : Space ≃ₜ Space} {L₀ : Space → Space}


/-- A homotopy through maps into a common physical gap. The wall is
fixed pointwise and labels may move on the plasma interface. -/
structure Track (E W : Set Space) (Φ χ : Space ≃ₜ Space) : Prop where
  outer : Φ '' E = χ '' E
  gap : Φ '' (W \ E) = χ '' (W \ E)
  moves : ∃ P : ℝ × Space → Space, ContDiff ℝ 2 P ∧
    (fun x => P (0,x)) = Φ ∧ (fun x => P (1,x)) = χ ∧
    ∀ t ∈ Icc (0:ℝ) 1, EqOn (fun x => P (t,x)) id Wᶜ ∧
      MapsTo (fun x => P (t,x)) (W \ E) (Φ '' (W \ E))

theorem primitive {P : ℝ × Space → Space} (c : ContDiff ℝ 2 P)
    (e : ∀ r ∈ Icc (0:ℝ) 1, EqOn (fun x => P (r,x)) id Wᶜ)
    (t : ℝ) (ht : t ∈ Icc 0 1) (L : Space → Space) :
    EqOn (fun x => MaterialPath.potential P L (t,x)) 0 Wᶜ := by
  intro x hx
  have d := Material.time_direction (Y := fun s y => P (s,y)) c (by norm_num) t x
  have k : HasDerivWithinAt (fun s => P (s,x)) 0 (Icc 0 1) t :=
    (hasDerivAt_const t x).hasDerivWithinAt.congr (fun s hs => e s hs hx) (e t ht hx)
  have i := uniqueDiffOn_Icc zero_lt_one t ht
  have j : fderiv ℝ P (t,x) (1,0) = 0 :=
    (d.hasDerivWithinAt.derivWithin i).symm.trans (k.derivWithin i)
  change MaterialPath.potential P L (t,x) = 0
  rw [MaterialPath.potential,j,inner_zero_right]

theorem push {S : Set Space} (d : MeasurableSet S) (g : Chart W V Φ)
    (l : EqOn L₀ Y (Φ '' S)) (b : EqOn X Z S) :
    (∫ x in Φ '' S, ⟪pushField Φ Z x,Y x⟫) = Endpoint.period S L₀ X Φ := by
  rw [push_pair d (g.smooth.of_le (by norm_num)) (g.backward.of_le (by norm_num))]
  apply setIntegral_congr_fun d
  intro x hx
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_right,l (mem_image_of_mem _ hx),b hx,real_inner_comm]

include u

theorem Track.period (e : Track (core v.S v.w) W Φ χ)
    (a : ContDiff ℝ 1 L₀) (b : ContDiff ℝ 1 X)
    (same : EqOn X (H+v.correction.Y) (W \ core v.S v.w))
    (closed : ∀ y ∈ Φ '' (W \ core v.S v.w), fieldCurl L₀ y = 0) :
    Endpoint.period (W \ core v.S v.w) L₀ X Φ = Endpoint.period (W \ core v.S v.w) L₀ X χ := by
  obtain ⟨P,c,r,t,g⟩ := e.moves
  have j := Relative.invariant (outer_side u) c a b same
    (fun s hs _ hx => closed _ ((g _ hs).2 hx))
    (fun _ hs l => integration u l (primitive c (fun i hi => (g i hi).1) _ hs L₀))
  rw [← Endpoint.slice c,← Endpoint.slice c,t,r] at j
  exact j.symm

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
