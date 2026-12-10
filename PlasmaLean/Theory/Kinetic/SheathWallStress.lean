/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.PhaseOccupation
import Mathlib.Tactic

/-! # Energy cost of kinetic traction at a material wall

All fluxes are one-way fluxes in the material frame. The incident momentum
distribution may be anisotropic and the charge density may be nonzero.
The low-momentum occupation is a classical distributional input. -/

public section
noncomputable section
namespace PlasmaLean.Kinetic.SheathWallStress

open MeasureTheory Set

/-- Relativistic mass shell, written with inverse light speed k. The right
side is linear in rest mass and kinetic energy, for integration over traces. -/
theorem momentum_price {m K p k w : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K)
    (hk : 0 ≤ k) (hw : 0 < w) (shell : p ^ 2 = 2 * m * K + (k * K) ^ 2) :
    p ≤ m * w / 2 + (1 / w + k) * K := by
  have hsq : 2 * m * K ≤ (m * w / 2 + K / w) ^ 2 := by
    have id : (m * w / 2 + K / w) ^ 2 - 2 * m * K =
        (m * w / 2 - K / w) ^ 2 := by field_simp; ring
    linarith only [id, sq_nonneg (m * w / 2 - K / w)]
  have hpos : 0 ≤ m * w / 2 + K / w := by positivity
  have hpos' : 0 ≤ k * K := mul_nonneg hk hK
  have h := mul_nonneg hpos hpos'
  have bound : p ≤ m * w / 2 + K / w + k * K := by
    by_contra! bad
    have sq := mul_self_lt_mul_self (add_nonneg hpos hpos') bad
    nlinarith only [sq, hsq, shell, h]
  linarith only [bound, show 1 / w * K = K / w by ring]

/-- Particles with momentum at least m U have K ≥ m U²/3 when U ≤ c.
Use K(p)=p²/(m+sqrt(m²+(p/c)²)), equivalently the mass shell. -/
theorem fast_mass_cost {m U K p k : ℝ} (hm : 0 < m) (hu : 0 < U)
    (hk : 0 ≤ k) (hK : 0 ≤ K) (sub : k * U ≤ 1) (fast : m * U ≤ p)
    (shell : p ^ 2 = 2 * m * K + (k * K) ^ 2) : m * U ^ 2 ≤ 3 * K := by
  by_contra! bad
  have p₀ := mul_self_le_mul_self (mul_nonneg hm.le hu.le) fast
  have hlin := mul_lt_mul_of_pos_left bad hm
  have bound₁ := mul_le_mul_of_nonneg_left bad.le hk
  have bound₂ := mul_le_mul_of_nonneg_right sub (mul_nonneg hm.le hu.le)
  have ks : k * K ≤ m * U / 3 := by nlinarith only [bound₁, bound₂]
  have ksq := mul_self_le_mul_self (mul_nonneg hk hK) ks
  nlinarith only [shell, p₀, hlin, ksq, sq_nonneg (m * U)]

/-- Integrate over a half-cube of momenta with the first coordinate inward.
Outside the cube use the kinetic-energy price of high momentum. Both
integrands already include the trace density and normal crossing speed. -/
theorem incident_mass_flux (j q : (Fin 3 → ℝ) → ℝ) {m U A : ℝ}
    (hm : 0 ≤ m) (hu : 0 < U) (hj : Integrable j) (hq : Integrable q)
    (hq₀ : ∀ᵐ p, 0 ≤ q p)
    (small : ∀ᵐ p, p ∈ Icc (fun i : Fin 3 => if i = 0 then 0 else -(m * U))
        (fun _ => m * U) → j p ≤ A * (m * U))
    (large : ∀ᵐ p, p ∉ Icc (fun i : Fin 3 => if i = 0 then 0 else -(m * U))
        (fun _ => m * U) → j p ≤ (3 / U ^ 2) * q p) :
    (∫ p, j p) ≤ 4 * A * (m * U) ^ 4 + (3 / U ^ 2) * ∫ p, q p := by
  let lo := fun i : Fin 3 => if i = 0 then 0 else -(m * U)
  let hi := fun _ : Fin 3 => m * U
  let box := Icc lo hi
  have hbox : MeasurableSet box := measurableSet_Icc
  have hmu := mul_nonneg hm hu.le
  have ordered : lo ≤ hi := by intro i; dsimp [lo, hi]; split <;> linarith
  have vol : volume.real box = 4 * (m * U) ^ 3 := by
    rw [Measure.real, Real.volume_Icc_pi_toReal ordered]
    simp [lo, hi, Fin.prod_univ_three]
    ring
  have ib : Integrable (box.indicator fun _ => A * (m * U)) volume :=
    (integrableOn_const (s := box) isCompact_Icc.measure_lt_top.ne).integrable_indicator hbox
  have iq := hq.const_mul (3 / U ^ 2)
  have h := integral_mono_ae hj (ib.add iq) (by
    filter_upwards [small, large, hq₀] with p hs hl hpos
    dsimp only [Pi.add_apply]
    by_cases inside : p ∈ box
    · rw [indicator_of_mem inside]
      exact (hs inside).trans (le_add_of_nonneg_right (by positivity))
    · rw [indicator_of_notMem inside, zero_add]
      exact hl inside)
  simp only [Pi.add_apply] at h
  rw [integral_add ib iq, integral_indicator hbox, setIntegral_const, smul_eq_mul, vol,
    integral_const_mul] at h
  linarith only [h, show 4 * (m * U) ^ 3 * (A * (m * U)) = 4 * A * (m * U) ^ 4 by ring]

/-- Integrate the affine price against the particle crossing count per area
and time. It bounds vector traction by the integral of momentum magnitude. -/
theorem crossing_traction {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (p m K : X → ℝ) {w k : ℝ} (ip : Integrable p ν) (im : Integrable m ν)
    (iK : Integrable K ν) (price : ∀ᵐ x ∂ν, p x ≤ w / 2 * m x + (1 / w + k) * K x) :
    (∫ x, p x ∂ν) ≤ w / 2 * (∫ x, m x ∂ν) + (1 / w + k) * ∫ x, K x ∂ν := by
  have h := integral_mono_ae ip ((im.const_mul _).add (iK.const_mul _)) price
  simp only [Pi.add_apply] at h
  rw [integral_add (im.const_mul _) (iK.const_mul _), integral_const_mul,
    integral_const_mul] at h
  exact h

/-- A passive wall can redistribute return directions and species. The two
conditions are on total returned rest mass and kinetic energy at that patch. -/
theorem passive_wall {s ji jo qi qo w k : ℝ} (hw : 0 < w) (hk : 0 ≤ k)
    (mass : jo ≤ ji) (energy : qo ≤ qi)
    (h : s ≤ w / 2 * (ji + jo) + (1 / w + k) * (qi + qo)) :
    s ≤ w * ji + 2 * (1 / w + k) * qi := by
  have a := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ w / 2)
  have b := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ 1 / w + k)
  linarith only [h, a, b]

/-- Conservative thermal phase cap for the summed three incident species.
The squared inverse thermal momenta per unit mass obey the Gaussian
comparison at 10 keV or higher. Cold sources and ash need their own budget. -/
theorem thermal_cap {D T e C : ℝ} (d : D ≤ 5e19 * 3.344e-27 * (5.78e-7 : ℝ) ^ 3)
    (t : T ≤ 5e19 * 5.01e-27 * (7.08e-7 : ℝ) ^ 3)
    (el : e ≤ 1e20 * 9.11e-31 * (9.53e-9 : ℝ) ^ 3)
    (sum : C ≤ D + T + e) : C ≤ 1.3e-25 := by linarith only [d, t, el, sum]

/-- The entire vector kinetic traction for a 10 MW/m² incident-energy cap. -/
theorem low_heat_traction {s j q : ℝ} (cap : q ≤ 1e7)
    (mass : j ≤ 4 * 1.3e-25 * (180000 : ℝ) ^ 4 + 3 / 180000 ^ 2 * q)
    (wall : s ≤ 130000 * j + 2 * (1 / 130000 + 1 / 299000000) * q) : s < 350 := by
  linarith only [cap, mass, wall]

/-- A directly pressure-bearing wall costs over 36 GW/m², with the same
low-momentum phase envelope and local passive return assumptions. -/
theorem pressure_wall_heat {s j q : ℝ} (load : 320000 ≤ s)
    (mass : j ≤ 4 * 1.3e-25 * (720000 : ℝ) ^ 4 + 3 / 720000 ^ 2 * q)
    (wall : s ≤ 505000 * j + 2 * (1 / 505000 + 1 / 299000000) * q) : 36e9 < q := by
  linarith only [load, mass, wall]

/-- A monoenergetic normal incident beam of fixed momentum flux can have
arbitrarily little energy flux when no incoming phase cap is imposed. -/
theorem cold_beam {m K p k S Q : ℝ} (hm : 0 < m) (hp : 0 < p) (hS : 0 ≤ S)
    (shell : p ^ 2 = 2 * m * K + (k * K) ^ 2) (beam : Q * p = S * K) :
    Q ≤ S * p / (2 * m) := by
  apply (le_div_iff₀ (by positivity)).mpr
  by_contra! bad
  have strict := mul_lt_mul_of_pos_right bad hp
  have h := mul_le_mul_of_nonneg_left
    (show 2 * m * K ≤ p ^ 2 by linarith only [shell, sq_nonneg (k * K)]) hS
  nlinarith only [h, strict, congrArg (fun x : ℝ => 2 * m * x) beam]

/-- At an endpoint the stated energy and mass bounds control the average
magnitude of the total (matter plus electromagnetic) momentum density. -/
theorem endpoint_momentum {g m K EM : ℝ} (hm : m ≤ 1e-6) (hK : K ≤ 5e6)
    (he : EM ≤ 20e6)
    (price : g ≤ 1500000 * m + (1 / 3000000 + 1 / 299000000) * K + EM / 299000000) : g < 3.3 := by
  linarith only [hm, hK, he, price]

/-- A toroidal field component has nonnegative straight-tube transverse
stress. Curvature can lower that stress by at most delta times field energy. -/
theorem transverse_field {δ ψ full tor : ℝ} (hψ : |ψ| ≤ δ)
    (ht : 0 ≤ tor) (hs : tor ≤ full) :
    tor - δ * full / 2 ≤ tor + ψ * (full / 2 - tor) := by
  have h := abs_le.mpr (show -(full / 2) ≤ full / 2 - tor ∧
      full / 2 - tor ≤ full / 2 by constructor <;> linarith)
  have e := mul_le_mul hψ h (abs_nonneg _) ((abs_nonneg _).trans hψ)
  rw [← abs_mul] at e
  linarith only [(abs_le.mp e).1]

/-- The whole-vessel bulk estimate before spacetime averaging. The electric
field entries are squared components scaled by permittivity (units of Pa). -/
theorem bulk_floor {μ δ ψ h t B Bφ E Eφ cap : ℝ} (hμ : 0 ≤ μ)
    (hψ : |ψ| ≤ δ) (ht : 0 ≤ t) (hb : 0 ≤ Bφ) (hb' : Bφ ≤ B) (hc : B ≤ cap)
    (he : 0 ≤ Eφ) (he' : Eφ ≤ E) :
    Bφ + μ * (h - δ * (t + E / 2)) - δ * cap / 2 ≤
    μ * (h + ψ * t + Eφ + ψ * (E / 2 - Eφ)) + Bφ + ψ * (B / 2 - Bφ) := by
  have b := transverse_field hψ hb hb'
  have e := transverse_field hψ he he'
  have t' := mul_le_mul_of_nonneg_right (abs_le.mp hψ).1 ht
  have d := (abs_nonneg _).trans hψ
  have e' := mul_le_mul_of_nonneg_left e hμ
  have p' := mul_le_mul_of_nonneg_left t' hμ
  have c' := mul_le_mul_of_nonneg_left hc d
  nlinarith only [b, e', p', c', mul_nonneg hμ he]

/-- Finite-time transverse weak balance in pressure units. The bulk and
boundary bounds include the kinetic and Maxwell terms on the actual vessel. -/
theorem pulse_virial {storage source bulk boundary field δ cap μ transverse bend wall : ℝ}
    (balance : bulk = boundary + storage - source)
    (inside : field + μ * (transverse - bend) - δ * cap / 2 ≤ μ * bulk)
    (outside : μ * boundary ≤ (2 + δ) * cap / 2 + μ * wall) :
    field + μ * (transverse - bend - wall - storage + source) ≤ (1 + δ) * cap := by
  rw [balance] at inside
  linarith only [inside, outside]

/-- The accepted microscopic reaction ceiling controls how far the pressure
could have grown in the last ten milliseconds before four-percent burn.
The hypotheses are the integrated rate and charged energy ledgers. -/
theorem last_burn_interval {b U defect emitted rateTime p : ℝ}
    (time : rateTime ≤ 0.01) (rate : 0.04 - b ≤ 0.09 * rateTime)
    (energy : 90 + 3020 * b - emitted ≤ U) (hd : defect ≤ 16)
    (pressure : p = 5e19 * 1.602176634e-16 * (2 / 3) * (U - defect)) :
    (emitted ≤ 0 → 1.025e6 < p) ∧ (emitted ≤ 6.2 * 4.7 → 870000 < p) ∧
      (emitted ≤ 6.2 * 9.4 → 714000 < p) := by
  constructor
  · intro he; linarith only [time, rate, energy, hd, pressure, he]
  constructor <;> intro he <;> linarith only [time, rate, energy, hd, pressure, he]

/-- The volume enclosed by the original outer mark is at least 27 percent
of the vessel for the recorded circular inclusions at any common scale. -/
theorem marked_volume_share {core vessel scale : ℝ} (hs : 0 ≤ scale)
    (inner : scale * (0.999 * 0.5216 : ℝ) ^ 2 ≤ core)
    (outer : vessel ≤ scale * (1.001 : ℝ) ^ 2) : 0.27 * vessel ≤ core := by
  linarith only [hs, inner, outer]

/-- A 10 ms interval with the stated pressure, whole-vessel flux, and
wall and endpoint budgets is incompatible with the candidate field ceiling. -/
theorem finite_field_ceiling {field μ δ cap transverse bend wall storage source : ℝ}
    (flux : (4.999 : ℝ) ^ 2 ≤ field) (hμ : 1.25e-6 ≤ μ)
    (hδ : δ ≤ 0.001) (hc : 0 ≤ cap) (core : 436800 ≤ transverse)
    (hb : bend ≤ 1000) (hw : wall ≤ 779) (hs : storage ≤ 2650) (hf : -1000 ≤ source)
    (virial : field + μ * (transverse - bend - wall - storage + source) ≤ (1 + δ) * cap) :
    (5.05 : ℝ) ^ 2 < cap := by
  by_contra! small
  have hnet : 431371 ≤ transverse - bend - wall - storage + source := by linarith
  have low : (1.25e-6 : ℝ) * 431371 ≤ μ * (transverse - bend - wall - storage + source) :=
    mul_le_mul hμ hnet (by norm_num) (by linarith)
  have high := (mul_le_mul_of_nonneg_right (show 1 + δ ≤ 1.001 by linarith) hc).trans
    (mul_le_mul_of_nonneg_left small (by norm_num))
  linarith only [flux, low, high, virial]

end PlasmaLean.Kinetic.SheathWallStress
