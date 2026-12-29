/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseBand

/-! # Heating of a pitch-weighted dipole line by inverse-frequency brightness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open GraphMetric GraphMetric.Cuts Mild.Pulse.Spatial

namespace Einstein

open Gyro Filter Topology

namespace Hue

open Dipole

def physical (μ : Measure ℝ) (b : ℝ) := Similarity.radiation b (power μ)

variable {L H b k : ℝ} {μ : Measure ℝ}

theorem overlap (a : Observer μ) (p : 0 < b) (l : L ≤ b*lowEdge 1)
    (u : b*highEdge 1 ≤ H) (A : ℝ) (h : k ∈ Ioo (0:ℝ) 55) :
    (∫ ν, shade L H A ν ∂physical μ b k) =
      (A*b*coefficient epsVac/mass^3)*(k*(2*mass+k))*(mass+k) := by
  let e := MeasurableEquiv.mulLeft₀ b p.ne'
  have y := mass_pos
  have j : 0 < coefficient epsVac := lt_of_lt_of_le (by norm_num) coefficient_range.1
  have r := h.1
  have eq : (fun ν => shade L H A (e ν)) =ᵐ[lines μ k] (fun ν => (A/b) * (gyroHz/ν)) := by
    filter_upwards [(a.fundamental.band zero_lt_one (M:=1) ⟨le_rfl,le_rfl⟩).support k h] with ν hn
    have w : b * ν ∈ Ioc L H := ⟨l.trans_lt (mul_lt_mul_of_pos_left hn.1 p),(mul_le_mul_of_nonneg_left hn.2 p.le).trans u⟩
    change shade L H A (b*ν) = _
    rw [shade,indicator_of_mem w]
    ring
  rw [physical,Similarity.radiation,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  change b^2 * (∫ ν, shade L H A ν ∂Measure.map e (power μ k)) = _
  rw [integral_map_equiv,power,spectrum,integral_smul_measure,
    powerFactor,Radial.unit_norm,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_congr_ae eq,integral_const_mul,a.mean_inverse h]
  field_simp

theorem single (a : Observer μ) (p : 0 < b) (l : L ≤ b*lowEdge 1)
    (u : b*highEdge 1 ≤ H) (A : ℝ) (h : k ∈ Ioo (0:ℝ) 55) :
    heating mass (physical μ b) (shade L H A) k =
      A*b*coefficient epsVac/mass * (3 + 5*properSq mass k) := by
  let q := A*b*coefficient epsVac/mass^3
  have y := mass_pos
  have j := h.1
  have z : 0 < mass+k := by positivity
  have g := (derivative y j q).mul ((hasDerivAt_id' k).const_add mass)
  have d : HasDerivAt (fun x => states mass x * ∫ ν, shade L H A ν ∂physical μ b x)
      (states mass k * (q*weight mass k)*(mass+k) +
        states mass k * (q*(k*(2*mass+k)))*1) k := by
    apply g.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds h] with x hx
    rw [overlap a p l u A hx]
    dsimp [q]
    ring
  have s := states_pos y j
  rw [heating,d.deriv]
  unfold weight pressureAt properSq q
  field_simp
  ring

end Hue

end Einstein
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
