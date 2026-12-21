/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistMarked

/-! # Preserving the Diophantine constants in the exact angular marking -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {B : Plane → Space} {t x r b : ℝ} {g : Plane → ℝ} {V : Set Space} {W : Space → Space}

theorem retained_offset (d : SectionWitness F R z ι) {η : ℝ} {n : ℕ}
    (hx : x ∈ CoilControl.retained η n) : offset d x / (2*π) ∈ CoilControl.retained η n := by
  rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']
  intro j hj k
  have e := hx j hj ((j:ℤ)*d.k-k)
  push_cast at e
  rw [show (j:ℝ)*((d.k:ℝ)-x)-k = -((j:ℝ)*x-(j*d.k-k)) by ring,abs_neg]
  exact e

def MarkedBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  CentralBranch d f ρ σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    |x-ι| < 1/4 → 0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → Marked d f W x

theorem mark_branch (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    {f : ℝ → ℝ} {ρ σ c N : ℝ} (pf : Function.Periodic f (2*π))
    (eq : range (fun u => d.chart.C (u,f u)) = range d.Z)
    (pr : 0 < ρ) (ins : band f ρ ⊆ strip d) (cov : range (torusMap R z) ⊆ V)
    (ann : CentralBranch d f ρ σ c V N) : MarkedBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a close pos W vac bd val
  exact marked d inside h ak a pos vac cov val pr pf eq ins
    (fun q hq => ((ann.1.1 W vac bd).2 q hq).2) close

end Persist

end PlasmaLean.Circular.Construction.Flow
