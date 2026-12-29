/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFastEnergy

/-! # Small-amplitude motions can have arbitrarily high material rates -/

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


include u

/-- Speed and launch energy alone cannot give a bound on the time
derivatives of density and field that is uniform in the separating
cutoff. Even the speed annulus can be chosen before prescribing the
lower bound. The cutoff, ball sizes and short times are allowed to
depend on the requested rate. This asserts no growth to fixed amplitude. -/
theorem fast_solution (pm : 0 < μ) (pq : q < p) (q₀ : 0 < q) (pr : 0 < ρ)
    (ps : 0 < σ) (pg : 1 < γ) {ε : ℝ} (pε : 0 < ε) :
    ∃ L ∈ Ioo 0 ε, ∀ a ∈ Ioc 0 L, ∀ b > (0:ℝ),
      ∃ φ, Cut φ (core v.R v.z) (core v.S v.w) ∧
      ∃ τ Z P, MovingFamily v H W μ p q ρ σ γ φ L τ Z P ∧
        EquilibriumLimit φ v.G Z τ ∧
        ∀ c : Space, ‖c‖ ∈ Icc a L →
          ∃ t ∈ Ioc 0 τ, RestBound (core v.R v.z) v.G (P c) (Icc 0 t) ε ∧
            (∀ s ∈ Icc 0 t, Evolution.motionEnergy v μ ρ σ (paths (P c)) s ∈ Ioo 0 ε) ∧
            Fast (P c) v.G (core v.S v.w \ closure (core v.R v.z)) t b := by
  obtain ⟨η,l,y⟩ := small_cap (totalMass v μ ρ σ) pε
  refine ⟨η/2,⟨half_pos l.1,(half_lt_self l.1).trans_le l.2⟩,?_⟩
  intro a q₁ b q₂
  have z := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) pm) (sub_pos.mpr pq)
  obtain ⟨R,r,w⟩ := choose_width (Real.sqrt_pos.mpr z) q₂ q₁.1
  obtain ⟨h,d,φ,f,g⟩ := magnetic_solution u pm pq q₀ pr ps pg r
  obtain ⟨τ,Z,P,m,e,_⟩ := g (η/2) (half_pos l.1)
  refine ⟨φ,f.toCut,τ,Z,P,m,e,?_⟩
  intro c k
  have j : c ∈ closedBall (0:Space) (η/2) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact k.2
  exact MovingFamily.fast u m f pm pr ps j (norm_pos_iff.mp (q₁.1.trans_le k.1))
    (k.2.trans_lt (half_lt_self l.1)) l.2 y q₂ (w h d c k.1)

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
