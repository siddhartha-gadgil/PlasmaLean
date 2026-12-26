/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WallCountCapacity
public import PlasmaLean.Design.FullBufferTracking

/-! # A neutral D/e trace with fixed species kinetic energies

Cold and warm belt moments are measured per particle in electronvolts.
The material pressure and one-way gross power use SI units.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ConservativeEdgeTrace
open Set

def blend (w a b : ℝ) : ℝ := (1 - w) * a + w * b

theorem linear_readout {V : Type*} [AddCommMonoid V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ)
    (v₀ v₁ : V) (w : ℝ) : L ((1 - w) • v₀ + w • v₁) = blend w (L v₀) (L v₁) := by
  simp [blend]

theorem fixed_moment (w x : ℝ) : blend w x x = x := by unfold blend; ring

/-- An exact fixed-support retuning for either energy or pressure. -/
theorem tune {a b target : ℝ} (low : a < target) (high : target < b) :
    ∃ w ∈ Ioo (0 : ℝ) 1, blend w a b = target := by
  have gap : 0 < b - a := by linarith
  refine ⟨(target - a) / (b - a), ⟨div_pos (sub_pos.mpr low) gap, ?_⟩, ?_⟩
  · apply (div_lt_one gap).mpr
    linarith
  · unfold blend
    field_simp [gap.ne']
    ring

/-- The nonrelativistic sphere estimate at the reference count bounds all three belts. -/
theorem belt_heat {ball : ℝ} (known : ball ≤ 5064 * (3 / 4.4) ^ 2) :
    ball * (1 + 6 * 3) / (0.98 * (1 + 3 * 3) ^ 2) < 457 ∧
    ball * (1 + 6 * 8.5) / (0.98 * (1 + 3 * 8.5) ^ 2) < 178 ∧
    ball * (1 + 6 * 9.1) / (0.98 * (1 + 3 * 9.1) ^ 2) < 168 := by
  norm_num at known ⊢
  constructor
  · linarith
  constructor <;> linarith

/-- The SI-calibrated inner energy and elementary exponential enclosures
give headroom for compact smoothing of the three distributions. -/
theorem belt_margins :
    (2 / 3 : ℝ) * 0.000077 * (1 / 5 + (404 - 1) / 2) / (1 / 3 + 3) < 0.0032 ∧
    (0.0000402 : ℝ) * (1 / 5 + (24160000 - 1) / 2) / (1 / 3 + 8.5) < 55 ∧
    162 < 2 / 2.0061 * (0.00003838 : ℝ) * (1 / 5 + (80190000 - 1) / 2) / (1 / 3 + 9.1) ∧
    (0.00003847 : ℝ) * 80200000 < 3090 ∧
    1 + 2 * (3090 : ℝ) / 510000 < 1.0061 ^ 2 := by norm_num

/-- A launch whose rare ultra-relativistic shell carries almost all the
raw pressure costs nearly 150 eV but cannot exceed that kinetic energy. -/
theorem launch_stock {coldPaid hotPaid energy : ℝ} (cold : coldPaid ≤ 0.004)
    (pressure : coldPaid + hotPaid = 50) (shell : 3 * (1000 / 1001) * hotPaid ≤ energy)
    (upper : energy < 3 * 50) : 149.8 < energy ∧ energy < 150 := by
  constructor <;> linarith

/-- A slow distribution storing the same launch energy has enough pressure
to bracket the common 99.5 eV interpolation endpoint. -/
theorem warm_pressure {energy pressure : ℝ} (launch : energy ∈ Ioo 149.8 150)
    (slow : energy ≤ 3 * 1.0061 / 2.0061 * pressure) (raw : pressure ≤ 2 / 3 * energy) :
    99.5 < pressure ∧ pressure < 100 := by constructor <;> linarith [launch.1, launch.2]

/-- For each species construct one 99.5 eV law, using its equal-energy
warm endpoint. The component on the original ultra shell is strictly reduced. -/
theorem common_endpoint {warm energy : ℝ} (above : 99.5 < warm) :
    ∃ w ∈ Ioo (0 : ℝ) 1, blend w 50 warm = 99.5 ∧ blend w energy energy = energy ∧
      1 - w < 1 := by
  obtain ⟨w, hw, pressure⟩ := tune (by norm_num : (50 : ℝ) < 99.5) above
  exact ⟨w, hw, pressure, fixed_moment w energy, by linarith [hw.1]⟩

/-- On the disconnected ultra-relativistic shell, the warm-only law is zero
and its absence fixes the time dependence of the entire angular plateau. -/
theorem ultra_peak (w α initial : ℝ) :
    blend w initial (blend α initial 0) = (1 - α * w) * initial := by unfold blend; ring

theorem peak_decreases {w₀ w₁ α initial : ℝ} (before : w₀ < w₁) (mix : 0 < α)
    (occupied : 0 < initial) :
    (1 - α * w₁) * initial < (1 - α * w₀) * initial := by
  apply mul_lt_mul_of_pos_right _ occupied
  linarith only [mul_lt_mul_of_pos_left before mix]

/-- Both species can now use the identical scalar, affine in actual core pressure. -/
theorem one_weight {p : ℝ} (gate : p ∈ Icc 480652.9902 955137) :
    let w := (p - 480652.9902) / (956499.450498 - 480652.9902)
    w ∈ Icc (0 : ℝ) 1 ∧ 2 * 3e22 * 1.602176634e-19 * blend w 50 99.5 = p := by
  dsimp [blend]
  constructor
  · constructor
    · exact div_nonneg (sub_nonneg.mpr gate.1) (by norm_num)
    · apply (div_le_one (by norm_num)).mpr
      linarith [gate.2]
  · ring

/-- Per-species maxima are added, so different intermediate energy-retuning
weights cannot spend the heat reserve twice. -/
theorem gross_margin {electron deuteron : ℝ}
    (e : electron ≤ 458 + (3 / 2 : ℝ) * 299792458 * 1e-14 * (480652.9902 / 2))
    (d : deuteron ≤ 8 + (3 / 2 : ℝ) * 299792458 * 1e-14 * (480652.9902 / 2)) :
    electron + deuteron < 470 := by linarith

/-- Extending these trace moments to a volume at launch would charge this
entire energy stock to the N414 absorbed-startup ledger. -/
theorem startup_cost {e d : ℝ} (he : e ∈ Ioo 149.8 150) (hd : d ∈ Ioo 149.8 150) :
    1440000 < (e + d) * 3e22 * 1.602176634e-19 ∧
    (e + d) * 3e22 * 1.602176634e-19 < 3 * 480652.9902 := by
  constructor <;> linarith [he.1, he.2, hd.1, hd.2]

end PlasmaLean.Design.ConservativeEdgeTrace
