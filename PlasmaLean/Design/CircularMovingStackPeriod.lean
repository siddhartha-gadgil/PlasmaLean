/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLayerRoom

/-! # The winding period in the reparametrized outer face of a stack -/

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

open PhaseData Stress RotationSeries
open scoped Classical

theorem CoerciveShellStack.observation_period {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q x τ : ℝ} {j : CurvedFace}
    (o : CoerciveShellStack j R z S w F G L μ p q 0 x 0 τ)
    (pos : ∀ a u, 0 < S a u)
    (small : ∀ y ∈ closure (core S w), infDist y mirrorAxis < 1) :
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*0)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r 0, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => 0)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        core i.R i.z = core S w ∧ i.Outward (core i.R i.z) ∧
        (∀ a u, 0 < i.R a u) ∧
        (∀ y ∈ closure (core i.R i.z), infDist y mirrorAxis < 1) ∧
        VacuumField U (L • i.Y) ∧ poloidalPeriod (L • i.Y) i.R i.z 0 = 0 ∧
        IsOpen U ∧ range i.toTestFace.map ⊆ U ∧ CoerciveShells j p q μ L i U τ := by
  obtain ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,_,_,_,_,_,_,_,en,_,oi,_,a,ha⟩ := o
  have ei : core i.R i.z = core S w := by unfold core; rw [← ran]; rfl
  rw [← ei] at oi small
  refine ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,ei,oi,rad pos,small,by rwa [hy],?_,
    isOpen_thickening,ran.subset.trans (self_subset_thickening pd _),en rfl⟩
  rw [hy]
  change meridional i.toTestFace.map (L • W) 0 = 0
  unfold meridional
  simp only [Pi.smul_apply, ha, a.period, mul_zero]

end Persist
end PlasmaLean.Circular.Construction.Flow
