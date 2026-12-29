/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftCompression

/-! # A fixed shell radius and simultaneous signed density changes -/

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

open Hyperbolic Interior

variable {φ : Space → ℝ} {T L τ : ℝ}
  {Z : Space → ℝ → Profile MHD.Index} {P : Space → ℝ → Space ≃ₜ Space}

include u

/-- The geometric constant can be selected before the cutoff, velocity
and flow. Each nonzero launch compresses and expands on two disjoint
open balls of shell labels. -/
theorem two_balls :
    ∃ R > (0:ℝ), ∀ {φ : Space → ℝ} {P : ℝ → Space ≃ₜ Space} {c : Space} {T : ℝ},
      Cut φ (core v.R v.z) (core v.S v.w) → c ≠ 0 → 0 < T →
      Regular P → P 0 = Homeomorph.refl _ → Material.velocity P 0 = ramp φ c →
      ∃ τ ∈ Ioc 0 T, OppositeRates P (core v.S v.w \ closure (core v.R v.z)) τ
        (‖c‖ / (2*R)) := by
  obtain ⟨R,r⟩ := v.dom.co.isBounded.subset_ball (circle 0)
  have p := Metric.mem_ball.mp (r (subset_closure (v.dom.nested u.pressure.2.1)))
  rw [dist_self] at p
  refine ⟨R,p,?_⟩
  intro φ P c T d h o a z w
  exact d.compression (subset_closure u.pressure.2.1) h v.dom.oo p
    (subset_closure.trans r) a z w o

theorem MovingFamily.compression (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P) :
    ∃ R > (0:ℝ), ∀ c ∈ closedBall (0:Space) L, c ≠ 0 →
      ∃ t ∈ Ioc 0 τ, OppositeRates (P c) (core v.S v.w \ closure (core v.R v.z)) t
        (‖c‖ / (2*R)) := by
  obtain ⟨R,r,b⟩ := two_balls u
  exact ⟨R,r,fun _ hc a => b d a h.positive (h.solve _ hc).motion.shell
    (h.run _ hc).start (h.launch _ hc)⟩

omit u in
/-- Coordinate-word convergence holds for the actual Eulerian shell
fields at their physical positions. All these points lie in the
current shell by `Cut.cover`. -/
theorem MovingFamily.current_jets (d : Cut φ (core v.R v.z) (core v.S v.w))
    (h : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    (e : EquilibriumLimit φ v.G Z τ) (ε : ℝ) (pe : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ c ∈ closedBall (0:Space) L, ‖c‖ < δ →
      ∀ t ∈ Icc 0 τ, ∀ x ∈ testing φ,
        x ∈ P c t '' (core v.S v.w \ core v.R v.z) ∧
        ∀ i, ∀ w ∈ words 4,
          |Limit.jet (MHD.physical v.G (P c) t) i w x -
            Limit.jet (MHD.quiet v.G t) i w x| < ε := by
  obtain ⟨δ,p,b⟩ := e ε pe
  refine ⟨δ,p,?_⟩
  intro c a k t ht x hx
  refine ⟨d.cover ((h.run c a).slice t ht) hx,?_⟩
  intro i w hw
  have j := (h.layer_eq a ht).eventuallyEq_of_mem (d.testing_open.mem_nhds hx)
  rw [MHD.jet_equal j]
  exact b c k i w hw t ⟨(neg_nonpos.mpr h.positive.le).trans ht.1,ht.2⟩ x (testing_sub _ hx)

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
