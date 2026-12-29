/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJoin

/-! # A nonrigid ideal core with a genuine change of volume -/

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

namespace Homology

open Drift Hyperbolic Interior

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {T : ℝ}

structure Family (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ : ℝ) (φ : Space → ℝ) (L T : ℝ) (Z : ℝ → ℝ → Profile MHD.Index)
    (P : ℝ → ℝ → Space ≃ₜ Space) : Prop where
  positive : 0 < T
  cut : Cut φ (core v.R v.z) (core v.S v.w)
  run : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 T) v.G (P k) (Z k)
  solve : ∀ k ∈ Icc (-L) L, Solution v H W μ p q ρ σ (4/3) (paths (P k)) (Icc 0 T)
  limit : EquilibriumLimit φ v.G Z T
  smooth : ∀ k, ∀ t ∈ Icc (-T) T, ContDiff ℝ 4 (Z k t)
  volume_eq : ∀ k ∈ Icc (-L) L, ∀ t ∈ Icc 0 T,
    volume.real (P k t '' core v.R v.z) = a k t ^ 3 * volume.real (core v.R v.z)
  distinct : ∀ k ∈ Icc (-L) L, k ≠ 0 → ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
    volume.real (P k t '' core v.R v.z) ≠ volume.real (P k s '' core v.R v.z)

include u

/-- At γ = 4/3 both sides of the inner pressure balance scale by
the same fourth power. Each bounded interval of rates has one time of
existence, for strictly expanding and strictly contracting solutions. -/
theorem existence (pm : 0 < μ) (pq : 0 < q) (pr : 0 < ρ) (ps : 0 < σ) (L : ℝ) (pL : 0 < L) :
    ∃ φ T Z P, Family v H W μ p q ρ σ φ L T Z P := by
  obtain ⟨φ,d⟩ := exists_cut v.dom.ci v.dom.oo v.nested
  have gas : MHD.Gas μ q σ (4/3) := ⟨pm,pq,ps,by norm_num⟩
  obtain ⟨T,pT,Z,P,h,e,g⟩ := Homology.uniform_run d (v.dom.oo.sdiff isClosed_closure)
    (shell_side u) gas L pL
  have m : 0 < volume.real (core v.R v.z) :=
    ENNReal.toReal_pos (v.dom.oi.measure_pos volume ⟨_,u.pressure.2.1⟩).ne'
      ((measure_mono subset_closure).trans_lt v.dom.ci.measure_lt_top).ne
  refine ⟨φ,T,Z,P,pT,d,fun k hk => (h k hk).1,?_,e,g,?_,?_⟩
  · intro k hk
    obtain ⟨r,b⟩ := h k hk
    exact Homology.from_flow u pr ps d (left_mem_Icc.mpr pT.le) r.start
      (fun t ht => ⟨r.slice _ ht,b t ht⟩)
  · exact fun k hk _ ht => ((h k hk).1.slice _ ht).core_volume d
  intro k hk n t ht s hs ne
  have r := (h k hk).1
  exact (r.slice t ht).volume_ne (r.slice s hs) d n ne m

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
