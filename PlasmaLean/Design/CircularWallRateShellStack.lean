/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRateShell

/-! # Matching interface images and the energy expansion on the constructed equilibrium -/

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

def RateShellStack (j : CurvedFace) (R z S w : ℝ → ℝ → ℝ) (F G : Space → Space) (L μ p q H x b : ℝ) :=
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => H)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        ((∀ a u, 0 < S a u) → ∀ a u, 0 < i.R a u) ∧
        Barriers i.toClockFace U ∧ MappedShells i U (L • W) ∧ TrialShells i U (L • W) ∧
        HodgeShells i U (L • W) ∧ MinimumShells i U (L • W) ∧
        PathShells i U (L • W) ∧
        BulkShells (core R z) (core S w \ core R z) F (L • G) p q μ L i U (L • W) ∧
        (H = 0 → RateShells j p q μ L i U) ∧
        i.Outward (core S w) ∧ i.GraphPair (L • W) U ∧
        ∃ a : WindingTrace i.toTestFace.map (G ∘ i.toTestFace.map) t x r b,
          ∀ y, W (i.toTestFace.map y) = a.X y

theorem EnergyShellStack.rates {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q H x b : ℝ} {j : CurvedFace}
    (o : EnergyShellStack j R z S w F G L μ p q H x b)
    (hp : H < p) (hq : H < q) (pm : 0 < μ)
    (rj : range j.toTestFace.map = range (torusMap R z))
    (nest : closure (core R z) ⊆ core S w) (axis : circle 0 ∈ core R z) :
    RateShellStack j R z S w F G L μ p q H x b := by
  obtain ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,gs,trial,hodge,mn,paths,
    bulk,en,rest⟩ := o
  refine ⟨δ,W,pδ,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,rad,bar,gs,trial,hodge,mn,paths,
    bulk,fun hz => (en hz).rates (hz ▸ hp.le) (hz ▸ hq.le) pm ?_ ?_,rest⟩
  · unfold TestFace.map at rj
    unfold core
    rw [rj]
    exact axis
  · unfold TestFace.map at ran
    unfold core
    rw [ran]
    exact nest (subset_closure axis)

end Persist

end PlasmaLean.Circular.Construction.Flow
