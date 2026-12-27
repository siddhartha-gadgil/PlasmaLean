/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventory
public import PlasmaLean.Design.CircularMovingGraphRelGateRaw

/-! # Thermal feedback from measured populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Rel.Transfer Kernel.Local.Reaction
variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

def Measurements (u : Cell) (t : ℝ) := ∀ i (g : Space → ℝ), Measurable g →
    (∫ x, u (i,x) * g x) = N * ∫ x, g x ∂speciesLaw z i t

namespace Measurements
variable {z} {u : Cell} (h : Measurements z u t)
include h

theorem number (i : Fin 6) : rawCount u i = N * (speciesLaw z i t).real univ := by
  simpa [rawCount] using h i (fun _ => 1) measurable_const

theorem electron (ht : t ∈ Icc 0 10) : rawCount u 2 = N := by
  rw [h.number]
  change N * (z.electronFlow t).real univ = N
  rw [z.electronFlow_eq ht,(z.particle_counts ht).2.2.2,mul_one]

theorem nuclei (ht : t ∈ Icc 0 10) :
    rawCount u 0 + rawCount u 1 = N*(1-2*z.s.burn t) ∧
    rawCount u 3 + rawCount u 4 = N*z.s.burn t := by
  obtain ⟨p,q,r,_⟩ := z.particle_counts ht
  simp only [h.number,← mul_add]
  change N * ((z.deuterons t).real univ + (z.tritons t).real univ) = _ ∧
    N * ((z.slow t).real univ + (z.helium t).real univ) = _
  rw [p,q,r]
  exact ⟨by ring,rfl⟩

theorem mean (ht : t ∈ Icc 0 10) : rawMean u = z.control.k t := by
  rw [rawMean,h.electron ht,h 2 (shellK _) (kinetic_meas _)]
  change N * (∫ x, shellK (restEnergy Bosch.electron) x ∂z.electronFlow t) / N = _
  rw [z.electronFlow_eq ht]
  have eq := (Species.Packet.electron (z.control.profile ht)).eval (shellK _) (kinetic_meas (restEnergy Bosch.electron))
  rw [Zone.electrons,← eq]
  change N * (z.control.profile ht).energy / N = _
  rw [(z.control.values ht).2.1,mul_div_cancel_left₀ _ (by linarith [z.density.1] : N ≠ 0)]

theorem gate (ht : t ∈ Icc 0 10) : rawGate a.p u = 1 := by
  have pos : 0 ≤ z.s.burn t := (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 3)).mp
    (z.s.counts ht).1.1 |>.trans (z.s.counts ht).2.1
  obtain ⟨m,n⟩ := h.nuclei ht
  obtain ⟨p,q⟩ := z.control.plateau ht
  change 3.74 < z.control.k t - a.p.low.energy at p
  change 0.9 < a.p.high.energy - z.control.k t at q
  unfold rawGate
  dsimp only
  rw [h.electron ht,h.mean ht]
  have bn : 0 ≤ N*z.s.burn t := mul_nonneg (by linarith [z.density.1]) pos
  suffices ∀ x y v w : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ v → 1 ≤ w → smoothTransition x * smoothTransition y * smoothTransition v * smoothTransition w = 1 by
    apply this <;> linarith [z.density.1,z.density.2]
  intro x y v w i j k l
  simp [smoothTransition.one_of_one_le i,smoothTransition.one_of_one_le j,
    smoothTransition.one_of_one_le k,smoothTransition.one_of_one_le l]

end Measurements
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
