/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationWindow

/-! # Arbitrary pulse length with sustained motion on a positive-volume ball -/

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

variable {m : Paths}

open Interior

variable {x : Space} {T : ℝ} {O : Set ℝ}

/-- The ball, positive energy floor and original subinterval are fixed
before prescribing the duration. Travel and relative-density separation
hold for every pair of distinct times, including both endpoints. Both
reference densities vary with duration. -/
theorem Solution.sustained (h : Solution v H W μ p q ρ σ γ m (Icc 0 T))
    (pt : 0 < T) (pm : 0 < μ) (hx : x ∈ core v.R v.z)
    (w : Material.velocity m.inner 0 x ≠ 0)
    (d : fieldDiv (Material.velocity m.inner 0) x ≠ 0)
    (o : O ∈ 𝓝 (motionEnergy v μ ρ σ m 0)) :
    ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ core v.R v.z ∧
      0 < kineticFloor m.inner μ ρ x r ∧
      ∀ S > 0,
        let a := τ/S
        Solution v H W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) (Icc 0 S) ∧
        RateBounds (m.dilate a).inner (Icc 0 S) x r ∧
        ∀ t ∈ Icc 0 S, motionEnergy v μ (ρ/a^2) (σ/a^2) (m.dilate a) t ∈
          Ici (kineticFloor m.inner μ ρ x r) ∩ O := by
  have k := motionEnergy_continuous h.motion μ ρ σ
  obtain ⟨τ,hτ,r,pr,g,z,e⟩ := rate_bounds_with h.motion.inner h.launch.1 v.dom.oi hx pt w d
    (p := fun t => motionEnergy v μ ρ σ m t ∈ O) ((k.tendsto 0) o)
  refine ⟨τ,hτ,r,pr,g,z.floor_pos pr pm h.innerMass,?_⟩
  intro S ps
  have a := (div_pos hτ.1 ps).ne'
  have i := mapsTo_duration hτ.1 ps
  refine ⟨h.dilate a (fun _ ht => Icc_subset_Icc_right hτ.2 (i ht)),z.dilate a i,?_⟩
  intro t ht
  rw [motionEnergy_dilate a]
  exact ⟨(z.floor_le h.motion.inner v.dom.ci g pm.le h.innerMass.le (i ht)).trans
    (le_add_of_nonneg_right (kinetic_nonneg _ _ pm.le h.shellMass.le _)), e _ (i ht)⟩

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
