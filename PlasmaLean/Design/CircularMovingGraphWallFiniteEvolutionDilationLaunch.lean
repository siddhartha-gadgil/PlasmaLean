/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationSustained

/-! # Small-launch reduction to an arbitrarily short local interior problem -/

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

namespace Interior

variable {P : ℝ → Space ≃ₜ Space} {Ω : Set Space} {B : Space → Space} {a : ℝ} {I' : Set ℝ}

variable {x : Space} {T ε : ℝ}

/-- One subinterval, ball and energy floor work simultaneously at all
positive durations and all positive resting-shell reference densities.
The moving core's reference density scales with the square of duration.
The launch velocity scales inversely with duration. -/
def PulseFamily (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ γ : ℝ) (P : ℝ → Space ≃ₜ Space) (T : ℝ) (x : Space) (ε : ℝ) :=
  ∃ τ ∈ Ioc 0 T, ∃ r > 0, ball x r ⊆ core v.R v.z ∧
    0 < kineticFloor P μ ρ x r ∧
    ∀ S > 0,
      let a := τ/S
      let R := dilate a P
      Cell (core v.R v.z) v.F R μ p (ρ/a^2) γ (Icc 0 S) ∧
      RateBounds R (Icc 0 S) x r ∧
      Material.velocity R 0 = a • Material.velocity P 0 ∧
      ∀ σ > 0,
        let m := coupled R rest.shell
        Solution v H W μ p q (ρ/a^2) σ γ m (Icc 0 S) ∧
        motionEnergy v μ (ρ/a^2) σ m 0 = cost (core v.R v.z) μ ρ (Material.velocity P 0) ∧
        ∀ t ∈ Icc 0 S, motionEnergy v μ (ρ/a^2) σ m t ∈ Ico (kineticFloor P μ ρ x r) ε

include u

theorem Cell.pulse_family (h : Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T))
    (pt : 0 < T) (pm : 0 < μ) (pr : 0 < ρ) (pg : 1 < γ) (hx : x ∈ core v.R v.z)
    (w : Material.velocity P 0 x ≠ 0) (d : fieldDiv (Material.velocity P 0) x ≠ 0)
    (l : cost (core v.R v.z) μ ρ (Material.velocity P 0) < ε) :
    PulseFamily v H W μ p q ρ γ P T x ε := by
  have k := kinetic_continuous h.regular v.dom.ci μ ρ
  have lim : ∀ᶠ t in 𝓝 (0:ℝ), kinetic (core v.R v.z) P μ ρ t < ε :=
    (k.tendsto 0).eventually (gt_mem_nhds l)
  obtain ⟨τ,hτ,r,hr,g,z,e⟩ := rate_bounds_with h.regular h.launch v.dom.oi hx pt w d lim
  refine ⟨τ,hτ,r,hr,g,z.floor_pos hr pm pr,?_⟩
  intro S ps
  have a := (div_pos hτ.1 ps).ne'
  have i := mapsTo_duration hτ.1 ps
  have y := h.dilate a (I' := Icc 0 S) (fun _ ht => Icc_subset_Icc_right hτ.2 (i ht))
  refine ⟨y,z.dilate a i,by rw [velocity_dilate,mul_zero],?_⟩
  intro σ hs
  refine ⟨core_solution u y (uniqueDiffOn_Icc ps) (div_pos pr (sq_pos_of_ne_zero a)) hs pg,
    ?_,?_⟩
  · rw [resting_energy,kinetic_dilate a,mul_zero]
    rfl
  · intro t ht
    rw [resting_energy,kinetic_dilate a]
    exact ⟨z.floor_le h.regular v.dom.ci g pm.le pr.le (i ht),e _ (i ht)⟩

/-- Realization for any positive local time suffices for every positive
pulse length, with the stated rescaling of the moving core mass. -/
theorem pulse_family_data (pm : 0 < μ) (pr : 0 < ρ) (pg : 1 < γ) (pe : 0 < ε) :
    ∃ V : Space → Space, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ core v.R v.z ∧ V (circle 0) ≠ 0 ∧ fieldDiv V (circle 0) ≠ 0 ∧
      cost (core v.R v.z) μ ρ V < ε ∧
      ∀ {T : ℝ} {P : ℝ → Space ≃ₜ Space}, 0 < T →
        Cell (core v.R v.z) v.F P μ p ρ γ (Icc 0 T) → Material.velocity P 0 = V →
        PulseFamily v H W μ p q ρ γ P T (circle 0) ε := by
  have x := u.pressure.2.1
  obtain ⟨V,c,k,s,w,d,e⟩ := small_pulse v.dom.oi x μ ρ pe
  refine ⟨V,c,k,s,w,d,e,?_⟩
  intro T P pt h j
  rw [← j] at w d e
  exact h.pulse_family u pt pm pr pg x w d e

end Interior

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
