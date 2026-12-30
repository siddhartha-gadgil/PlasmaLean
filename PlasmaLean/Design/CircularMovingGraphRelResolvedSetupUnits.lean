/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSetupBudget
public import PlasmaLean.Design.CircularMovingGraphRelHeatSI
public import PlasmaLean.Design.CircularMovingGraphRelOperationSI

/-! # Converting the measured launch to particle counts and joules -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved.Setup
open Mild Rel.Transfer PhotonCost Mollifier
open Rel.Kernel.Local.Reaction (species_ae)
open Mild.Pulse
open Stability Cuts
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {θ : Mollifier.Traces v} {J : Gaps θ}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10}
    {d : BalancedPulse b W S w Λ L F hi rate} {u : ℝ → Space → Cell}

/-- The inventory in particles, with the spatial coordinate in metres. -/
def particles (u : ℝ → Space → Cell) (i : Fin 6) :=
  ∫ z, 10^20 * rawCount (Operation.restore u 0 z) i

/-- Total launch kinetic energy in joules, counting the six species. -/
def kinetic (u : ℝ → Space → Cell) :=
  ∫ z, Spatial.pressureUnit * totalHeat (Operation.restore u 0 z)

/-- The prescribed absorbed charge in joules uses the true initial inventory. -/
def startup (u : ℝ → Space → Cell) :=
  50 * Fusion.keV * particles u 2

/-- The unused allowance at each point, in joules per cubic metre. -/
def localLoss (u : ℝ → Space → Cell) (z : Space) :=
  Spatial.pressureUnit * (50 * rawCount (Operation.restore u 0 z) 2 -
    totalHeat (Operation.restore u 0 z))

theorem change_units (f : Cell → ℝ) :
    (∫ z, f (Operation.restore u 0 z)) = SI.light^3 * ∫ z, f (u 0 z) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun z => f (u 0 z))
    Spatial.light_pos.le
  rw [show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul] at h
  exact h

theorem change_units_int {f : Cell → ℝ} (h : Integrable (fun z => f (u 0 z))) :
    Integrable (fun z => f (Operation.restore u 0 z)) :=
  h.comp_smul (inv_ne_zero Spatial.light_pos.ne')

theorem particles_eq (p : 0 < Λ) (i : Fin 6) :
    particles u i = 10^20 * (SI.light*Λ)^3 * stock u Λ i := by
  rw [particles,stock,integral_const_mul,change_units (fun z => rawCount z i)]
  field_simp

theorem kinetic_eq (p : 0 < Λ) :
    kinetic u = Distributed.jouleUnit * Λ^3 * six_heat u Λ := by
  rw [kinetic,Distributed.jouleUnit,six_heat,integral_const_mul,change_units totalHeat]
  field_simp

theorem startup_eq (p : 0 < Λ) :
    startup u = Distributed.jouleUnit * Λ^3 * (50 * electrons u Λ) := by
  rw [startup,particles_eq p]
  change 50 * Fusion.keV * (10^20 * (SI.light*Λ)^3 * electrons u Λ) = _
  rw [Distributed.jouleUnit,Spatial.pressureUnit]
  ring

theorem Budget.measured (a : Budget u Λ) :
    (∀ i, Integrable (fun z => 10^20 * rawCount (Operation.restore u 0 z) i)) ∧
    Integrable (fun z => Spatial.pressureUnit * totalHeat (Operation.restore u 0 z)) ∧
    Integrable (localLoss u) := by
  have n (i : Fin 6) := change_units_int (f:=fun z => rawCount z i) (a.count_int i)
  have k := change_units_int (f:=totalHeat) a.total_int
  exact ⟨fun i => (n i).const_mul _,k.const_mul _,(((n 2).const_mul _).sub k).const_mul _⟩

theorem Budget.preparation (a : Budget u Λ) :
    kinetic u + (∫ z, localLoss u z) = startup u := by
  have n := change_units_int (f:=fun z => rawCount z 2) (a.count_int 2)
  have k := change_units_int (f:=totalHeat) a.total_int
  unfold kinetic localLoss startup particles
  rw [integral_const_mul,integral_const_mul,integral_sub (n.const_mul 50) k,
    integral_const_mul,integral_const_mul,Spatial.pressureUnit]
  ring

theorem local_margin (tr : d.evolution.Traced u) :
    ∀ᵐ z, 1.16 * Fusion.keV * (10^20 * rawCount (Operation.restore u 0 z) 2)
      ≤ localLoss u z := by
  have k : QuasiMeasurePreserving (fun z : Space => SI.light⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  filter_upwards [k.ae (readings tr)] with z j
  unfold localLoss Operation.restore
  rw [j.stocks,Spatial.pressureUnit]
  have h := mul_le_mul_of_nonneg_left j.budget
    (show (0:ℝ) ≤ 10^20 * Fusion.keV by norm_num [Fusion.keV])
  linarith only [h]

theorem local_nonneg (tr : d.evolution.Traced u) :
    0 ≤ᵐ[volume] localLoss u := by
  have k : QuasiMeasurePreserving (fun z : Space => SI.light⁻¹ • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  filter_upwards [k.ae (readings tr),local_margin tr] with z j h
  exact le_trans (mul_nonneg (by norm_num [Fusion.keV])
    (mul_nonneg (by norm_num) j.nonneg)) h

end Matched.Resolved.Setup
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
