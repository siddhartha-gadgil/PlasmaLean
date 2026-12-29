/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFlow
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftChart
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWork

/-! # The full moving equations from a local shell solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {T : ℝ}

include u

theorem shell_side : Side (core v.S v.w \ closure (core v.R v.z)) v.G := by
  have s := middle_side u
  have d : core v.S v.w \ closure (core v.R v.z) ⊆ core v.S v.w \ core v.R v.z :=
    fun _ h => ⟨h.1,fun y => h.2 (subset_closure y)⟩
  obtain ⟨A,o,m,g⟩ := s.ext
  exact ⟨s.cp.of_isClosed_subset isClosed_closure (closure_mono d),
    v.dom.oo.measurableSet.diff isClosed_closure.measurableSet,
    ⟨A,o,(closure_mono d).trans m,g⟩,
    fun x hx => s.curl x (d hx), fun x hx => s.div x (d hx)⟩

theorem from_flow (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (z : 0 ∈ I)
    (a : P 0 = Homeomorph.refl _)
    (r : ∀ t ∈ I, Slice φ c P t ∧
      Interior.Balance (band φ (5/32) (27/32)) v.G P μ q σ γ t) :
    Solution v H W μ p q ρ σ γ (paths P) I := by
  have k := (r 0 z).1.regular
  have e : core v.S v.w ⊆ W := subset_closure.trans u.gap
  refine ⟨⟨k,k,k,fun _ ht _ _ => (r _ ht).1.positive _,
    fun _ ht _ _ => (r _ ht).1.positive _,fun _ ht => (r _ ht).1.chart d e,
    fun _ _ => rfl, fun _ _ => rfl⟩,⟨a,a,a⟩,pr,ps,pg,?_⟩
  intro t ht
  obtain ⟨h,b⟩ := r t ht
  exact ⟨_,h.static d (outer_side u).md (Rest.vacuum u),momentum u ρ σ γ d h b⟩

/-- Only an interior shell layer needs to be solved by local PDE theory.
The two pressure jumps and the vacuum law are inherited from the
equilibrium, with the inner jump tested in the translating frame. -/
theorem from_layer (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (o : 0 < T)
    {n : ℝ → Space → ℝ} {X L : ℝ → Space → Space}
    (h : Layer φ c (Icc (-T) T) v.G μ q σ γ n X L) :
    ∃ τ > (0:ℝ), ∃ P : ℝ → Space ≃ₜ Space,
      Solution v H W μ p q ρ σ γ (paths P) (Icc 0 τ) ∧
      (∀ x, Material.velocity P 0 x = joined φ c X 0 x) ∧
      ∀ t ∈ Icc 0 τ, Slice φ c P t := by
  obtain ⟨τ,l,P,a,e,r⟩ := h.flow d o
  exact ⟨τ,l,P,from_flow u pr ps pg d (left_mem_Icc.mpr l.le) a r,
    e,fun _ ht => (r _ ht).1⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
