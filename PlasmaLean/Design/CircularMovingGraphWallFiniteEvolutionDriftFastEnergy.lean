/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftFastRates

/-! # Uniform launch caps independent of the thickness -/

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

variable {c : Space} {η ε : ℝ}

theorem RestBound.mono {D : Set Space} {B : Space → Space} {Q : ℝ → Space ≃ₜ Space}
    {I I' : Set ℝ} (h : RestBound D B Q I η) (i : I' ⊆ I) (e : η ≤ ε) :
    RestBound D B Q I' ε :=
  ⟨fun _ ht x => (h.speed _ (i ht) x).trans_le e,
    fun _ ht x => (h.displacement _ (i ht) x).trans_le e,
    fun _ ht x => (h.density _ (i ht) x).trans_le e,
    fun _ ht x => (h.magnetic _ (i ht) x).trans_le e,fun _ ht => h.core _ (i ht)⟩

def totalMass (v : TraceVacuum l j A M G F) (μ ρ σ : ℝ) :=
  volume.real (core v.R v.z) * (μ*ρ) + volume.real (core v.S v.w \ core v.R v.z) * (μ*σ)

include u

theorem MovingFamily.kinetic (a : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ)
    (k : c ∈ closedBall (0:Space) L) (n : c ≠ 0) (ht : t ∈ Icc 0 τ)
    (b : ∀ x, ‖Material.velocity (P c) t x‖ < η) :
    Evolution.motionEnergy v μ ρ σ (paths (P c)) t ∈ Ioc 0 (totalMass v μ ρ σ * η^2) := by
  have r := a.run c k
  have g := (r.slice t ht).regular
  have m := u.pressure.2.1
  have y := constant_speed a.positive d r.slice ht m
  refine ⟨add_pos_of_pos_of_nonneg (kinetic_pos g v.dom.ci v.dom.oi pm pr m (y.trans_ne n))
    (kinetic_nonneg _ _ pm.le ps.le t),?_⟩
  rw [totalMass,add_mul]
  exact add_le_add (kinetic_cap g v.dom.ci pm pr b) (kinetic_cap g (middle_side u).cp pm ps b)

theorem MovingFamily.fast (a : MovingFamily v H W μ p q ρ σ γ φ L τ Z P)
    {h β b : ℝ} (d : Collar φ (core v.R v.z) (core v.S v.w) v.G h β)
    (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ)
    (k : c ∈ closedBall (0:Space) L) (n : c ≠ 0) (speed : ‖c‖ < η)
    (small : η ≤ ε) (energy : totalMass v μ ρ σ * η^2 < ε)
    (m : 0 < b) (rate : b ≤ (‖c‖/h)/2 ∧ b ≤ (‖c‖/h)*β/4) :
    ∃ t ∈ Ioc 0 τ, RestBound (core v.R v.z) v.G (P c) (Icc 0 t) ε ∧
      (∀ s ∈ Icc 0 t, Evolution.motionEnergy v μ ρ σ (paths (P c)) s ∈ Ioo 0 ε) ∧
      Fast (P c) v.G (core v.S v.w \ closure (core v.R v.z)) t b := by
  have r := a.run c k
  obtain ⟨S,l,y⟩ := d.toCut.short_rest (middle_side u) ((norm_nonneg _).trans_lt speed)
    speed a.positive r.start (a.launch _ k) r.slice
  obtain ⟨T,p,j⟩ := MovingFamily.magnetic_change u d a k n
  have low := min_le_left S T
  have high : min S T ≤ τ := low.trans l.2
  have z := Icc_subset_Icc_right (b := 0) low
  refine ⟨_,⟨lt_min l.1 p.1,high⟩,y.mono z small,?_,j.fast m rate.1 rate.2 (min_le_right S T)⟩
  intro s hs
  have g := MovingFamily.kinetic u a d.toCut pm pr ps k n
    (Icc_subset_Icc_right high hs) (y.speed s (z hs))
  exact ⟨g.1,g.2.trans_lt energy⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
