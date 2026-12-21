/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistOrder

/-! # Graph dynamics for every matching pressure trace -/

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

def Central (d : SectionWitness F R z ι) (f : ℝ → ℝ) (W : Space → Space) (x : ℝ) :=
  Rotates d.Z W x ∧ ∃ H : ℝ ≃o ℝ, (∀ u, H (u+2*π) = H u + 2*π) ∧
    ∀ u, lifted d (back W (2*π)) (u,f u) = (H u,f (H u))

def CentralBranch (d : SectionWitness F R z ι) (f : ℝ → ℝ) (ρ σ c : ℝ) (V : Set Space)
    (N : ℝ) :=
  Annular d (band f ρ) σ c V N ∧
  ∀ (t x r b : ℝ) (a : WindingTrace (torusMap R z) (target p ∘ torusMap R z) t x r b),
    0 < r → ∀ W : Space → Space, VacuumField V W →
    (∀ m ∈ V, ‖W m - target p m‖ ≤ N ∧ ‖fderiv ℝ W m - fderiv ℝ (target p) m‖ ≤ N) →
    (∀ q, W (torusMap R z q) = a.X q) → Central d f W x

theorem central_branch (d : SectionWitness F R z ι) (inside : ∀ u, d.Z u ∈ F.LaunchDomain)
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    {f : ℝ → ℝ} {ρ σ c N : ℝ} (cf : Continuous f) (pf : Function.Periodic f (2*π))
    (eq : range (fun u => d.chart.C (u,f u)) = range d.Z)
    (pr : 0 < ρ) (ins : band f ρ ⊆ strip d) (cov : range (torusMap R z) ⊆ V)
    (ann : Annular d (band f ρ) σ c V N) : CentralBranch d f ρ σ c V N := by
  refine ⟨ann,?_⟩
  intro t x r b a pos W vac bd val
  have rot := rotates d inside h ak a pos vac cov val
  refine ⟨rot,?_⟩
  have maps : MapsTo (back W (2*π)) (range d.Z) (range d.Z) := by
    obtain ⟨Y,_,_,_,_,im,step⟩ := rot
    rw [← im]
    rintro _ ⟨s,rfl⟩
    exact ⟨_,(step s).symm⟩
  obtain ⟨deg,tw⟩ := ann.1 W vac bd
  have m (s) : (s,f s) ∈ band f ρ := by simpa [band] using pr
  have inv := graph_invariant d pr pf eq ins (fun q hq => (tw q hq).2) maps
  have inj := (ann.2 W vac bd).2.1
  exact order_lift cf pf (fun s => (tw _ (m s)).2.2.2.1) inv
    (fun u v e => congrArg Prod.fst (inj (m u) (m v) e)) deg

end Persist

end PlasmaLean.Circular.Construction.Flow
