/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.MarkedMagnetCycle
public import PlasmaLean.Design.ReactiveFieldSlew
import Mathlib.Tactic

/-! # Finite-pulse cost of a chamber with constant total boundary pressure

The vertical and horizontal magnetic second moments are measured in the laboratory
frame. Test the momentum balance with a traceless affine displacement, including
the measured boundary traction. Only the whole-vessel cut flux is prescribed.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ChamberFluxEnergy
open MeasureTheory Set

/-- The three Cartesian diagonal weak stress identities, at constant total
boundary pressure, force equal magnetic moments. All quantities are averaged
using the same reference volume. Independent wall-work errors are retained. -/
theorem affine_stress {x y z total μ wx wy wz : ℝ}
    (sx : total - x = μ * wx) (sy : total - y = μ * wy) (sz : total - z = μ * wz) :
    3 * (x + y) = 2 * (x + y + z) + μ * (2 * wz - wx - wy) := by
  linear_combination -sx - sy + 2 * sz

/-- The boundary work detects only the variation of total pressure. Here
the signed weight is the normal component of the traceless affine test. -/
theorem wall_variation {X : Type*} [MeasurableSpace X] (area : Measure X) (q w : X → ℝ)
    (c : ℝ) {δ : ℝ} (iw : Integrable w area) (iq : Integrable (fun x => q x * w x) area)
    (constantWork : (∫ x, w x ∂area) = 0) (variation : ∀ᵐ x ∂area, |q x - c| ≤ δ) :
    |∫ x, q x * w x ∂area| ≤ δ * ∫ x, |w x| ∂area := by
  have hsub : (fun x => (q x - c) * w x) = (fun x => q x * w x) - fun x => c * w x := by
    funext x; dsimp; ring
  have i : Integrable (fun x => (q x - c) * w x) area := hsub ▸ iq.sub (iw.const_mul c)
  have equal : (∫ x, (q x - c) * w x ∂area) = ∫ x, q x * w x ∂area := by
    simp_rw [sub_mul]
    rw [integral_sub iq (iw.const_mul c), integral_const_mul, constantWork, mul_zero, sub_zero]
  rw [← equal, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae i.abs (iw.abs.const_mul _)
  filter_upwards [variation] with x hx
  simpa only [abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (w x))

/-- A cut-flux integral over an arbitrary subdomain uses the subdomain's
physical measure, without renormalizing its field energy to the whole torus. -/
theorem cut_piece {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (v h : X → ℝ) (iv : Integrable v ν) (ih : Integrable h ν)
    (projection : ∀ᵐ x ∂ν, v x ^ 2 ≤ h x) :
    (∫ x, v x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, h x ∂ν := by
  have price := WallFluxPressure.weighted_moment_sq_le ν (w := fun _ => 1)
    (v := v) (e := h) (by simp) projection (integrable_const 1)
    (by simpa using iv) (by simpa using ih)
  simpa using price

private theorem two_piece_cauchy {a b U V u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : u ^ 2 ≤ a * U) (hv : v ^ 2 ≤ b * V) :
    (u + v) ^ 2 ≤ (a + b) * (U + V) := by
  have bound {x c E : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) (hx : x ^ 2 ≤ c * E) :
      |x| ≤ Real.sqrt c * Real.sqrt E := by
    apply le_of_sq_le_sq _ (by positivity)
    simpa [mul_pow, sq_abs, Real.sq_sqrt hc, Real.sq_sqrt hE] using hx
  have lim := (abs_add_le u v).trans (add_le_add (bound ha hU hu) (bound hb hV hv))
  calc
    (u + v) ^ 2 = |u + v| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt a * Real.sqrt U + Real.sqrt b * Real.sqrt V) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) lim 2
    _ ≤ ((Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2) *
        ((Real.sqrt U) ^ 2 + (Real.sqrt V) ^ 2) := by
      nlinarith only [sq_nonneg (Real.sqrt a * Real.sqrt V - Real.sqrt b * Real.sqrt U)]
    _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hU, Real.sq_sqrt hV]

/-- A union of chambers occupies f of the domain. Its integrated horizontal
moment is at most two thirds of its energy plus an affine-work allowance.
The rest of the domain can take an arbitrary share of the retained cut flux. -/
theorem chamber_fraction {f U V H u v d : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hd : 0 ≤ d) (stress : 3 * H ≤ 2 * U + d)
    (inside : u ^ 2 ≤ f * H) (outside : v ^ 2 ≤ (1 - f) * V) :
    (u + v) ^ 2 ≤ (1 - f / 3) * (U + V + d / 2) := by
  have a : 0 ≤ 2 * f / 3 := by linarith only [hf.1]
  have eu : 0 ≤ U + d / 2 := by positivity
  have b := sub_nonneg.mpr hf.2
  have bound : u ^ 2 ≤ (2 * f / 3) * (U + d / 2) := by
    linarith only [inside, mul_le_mul_of_nonneg_left stress hf.1]
  have cost := two_piece_cauchy a b eu hV bound outside
  linarith only [cost]

/-- The cut flux and both partial energies come from the very same field
on the same normalized vessel. h is the squared horizontal component,
and e the full squared field in T². -/
theorem integrated_chambers {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {A : Set X} (hA : MeasurableSet A) (v h e : X → ℝ)
    (iv : Integrable v ν) (ih : Integrable h ν) (ie : Integrable e ν)
    (project : ∀ᵐ x ∂ν, v x ^ 2 ≤ h x ∧ h x ≤ e x) {d : ℝ} (hd : 0 ≤ d)
    (stress : 3 * (∫ x in A, h x ∂ν) ≤ 2 * (∫ x in A, e x ∂ν) + d) :
    (∫ x, v x ∂ν) ^ 2 ≤ (1 - ν.real A / 3) * ((∫ x, e x ∂ν) + d / 2) := by
  have he := project.mono fun x hx => (sq_nonneg (v x)).trans (hx.1.trans hx.2)
  have pos (B : Set X) : 0 ≤ ∫ x in B, e x ∂ν := integral_nonneg_of_ae (ae_restrict_of_ae he)
  have one := cut_piece (ν.restrict A) v h iv.integrableOn ih.integrableOn
    (ae_restrict_of_ae (project.mono fun _ hx => hx.1))
  have two := cut_piece (ν.restrict Aᶜ) v e iv.integrableOn ie.integrableOn
    (ae_restrict_of_ae (project.mono fun _ hx => hx.1.trans hx.2))
  simp only [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at one two
  rw [measureReal_compl hA] at two
  simp only [probReal_univ] at two
  have cost := chamber_fraction (f := ν.real A) ⟨measureReal_nonneg, measureReal_le_one⟩
    (pos A) (pos Aᶜ) hd stress one two
  rwa [integral_add_compl hA iv, integral_add_compl hA ie] at cost

/-- A 5.2 T RMS budget limits the entire constant-traction volume even
when an unrestricted exterior is allowed to carry as much flux as possible. -/
theorem volume_at_five_tesla {f F W : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    (flux : 4.999 ≤ F) (energy : W ≤ 5.2 ^ 2)
    (test : F ^ 2 ≤ (1 - f / 3) * W) : f < 0.22745 := by
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (4.999 : ℝ)) flux 2
  linarith only [test, hs, mul_le_mul_of_nonneg_left energy (by linarith [hf.2] : 0 ≤ 1 - f / 3)]

/-- A whole-vessel affine wall-work reading needed to reconcile a retained
cut flux with a moderate RMS field. Work is signed, per m³ of the vessel. -/
theorem whole_work_price {F W H work μ : ℝ} (flux : 4.999 ≤ F) (projection : F ^ 2 ≤ H)
    (energy : W ≤ 5.2 ^ 2) (hm : 0 < μ) (muUpper : μ ≤ 1.257e-6)
    (balance : 3 * H = 2 * W + μ * work) : 16.61e6 < work := by
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (4.999 : ℝ)) flux 2
  by_contra! small
  linarith only [hs, projection, energy, balance, mul_le_mul_of_nonneg_left small hm.le,
    mul_le_mul_of_nonneg_right muUpper (by norm_num : 0 ≤ (16.61e6 : ℝ))]

/-- The cost of a full chamber is an absolute stored-energy requirement.
It compares stored joules per cubic metre with the actual dimensional flux. -/
theorem full_storage {F μ E : ℝ} (flux : 4.999 ≤ F) (hm : μ ≤ 1.257e-6) (he : 0 ≤ E)
    (balance : 3 * F ^ 2 ≤ 4 * μ * E) : 14.91e6 < E := by
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (4.999 : ℝ)) flux 2
  linarith only [hs, balance, mul_le_mul_of_nonneg_right hm he]

/-- The two-body rate bound is needed only where the actual tritium density
is positive. All integrals use the same volume convention. -/
theorem spatial_hazard {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (rate nD nT : X → ℝ) {stock : ℝ} (ir : Integrable rate ν) (it : Integrable nT ν)
    (pairs : ∀ᵐ x ∂ν, rate x ≤ 1.8e-21 * nD x * nT x)
    (density : ∀ᵐ x ∂ν, 0 ≤ nT x ∧ (0 < nT x → nD x ≤ 1.01 * 5e19))
    (inventory : (∫ x, nT x ∂ν) ≤ stock) : (∫ x, rate x ∂ν) ≤ 0.0909 * stock := by
  have h : (∫ x, rate x ∂ν) ≤ ∫ x, 0.0909 * nT x ∂ν := by
    apply integral_mono_ae ir (it.const_mul _)
    filter_upwards [pairs, density] with x hx hd
    obtain hz | hp := eq_or_lt_of_le hd.1
    · simpa only [← hz, mul_zero] using hx
    · linarith only [hx, mul_le_mul_of_nonneg_right (hd.2 hp) hd.1]
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left inventory (by norm_num))

/-- Integrate the nuclear hazard against the evolving tritium inventory.
The source, D-density bound and remaining T number may vary over the gate. -/
theorem burn_count (rate : ℝ → ℝ) {t stock : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable rate volume 0 t)
    (cap : ∀ s ∈ Icc (0 : ℝ) t, rate s ≤ 0.0909 * stock) :
    (∫ s in (0 : ℝ)..t, rate s) ≤ 0.0909 * stock * t := by
  have h := intervalIntegral.integral_mono_on ht hi
    (intervalIntegrable_const (c := 0.0909 * stock)) cap
  simpa [intervalIntegral.integral_const, mul_comm, mul_left_comm, mul_assoc] using h

/-- The prepared tritium inventory is supported inside radius 0.75ℓ;
the volume denominator is the actual vessel including the wall displacement. -/
theorem stock_per_volume {stock : ℝ} (load : 0.99966 ^ 2 * stock ≤ 0.75 ^ 2 * 5e19) :
    stock < 2.815e19 := by linarith only [load]

/-- Actual charge-coupled energy added by fusion, with the emitted neutrons
transported separately, is strictly below 1.686 MJ/m³ per elapsed second
when the stock and hazard measurements used here hold. -/
theorem charged_gain {t stock events gain : ℝ} (ht : 0 ≤ t) (hs : stock ≤ 2.815e19)
    (count : events ≤ 0.0909 * stock * t)
    (source : gain ≤ 4110 * 1.602176634e-16 * events) : gain ≤ 1.686e6 * t := by
  linarith only [count, source, mul_le_mul_of_nonneg_right hs ht, ht]

/-- No prefix of the fixed 1.5-second pulse can afford the full chamber even
if all available charged and electric energy is transferred to its magnetic field. -/
theorem no_full_chamber_on_gate {t F μ stored available gain : ℝ}
    (gate : t ≤ 1.5) (initial : available ≤ 12e6) (charged : gain ≤ 1.686e6 * t)
    (ledger : stored ≤ available + gain) (he : 0 ≤ stored) (flux : 4.999 ≤ F)
    (hm : μ ≤ 1.257e-6) : ¬ 3 * F ^ 2 ≤ 4 * μ * stored := by
  intro eqn
  linarith only [full_storage flux hm he eqn, gate, initial, charged, ledger]

/-- At a measured lower fraction f₀ the absolute energy threshold persists
when the exterior field and the flux share on each side are arbitrary. -/
theorem partial_storage {f f₀ F μ E : ℝ} (frac : f ∈ Icc (0 : ℝ) 1) (size : f₀ ≤ f)
    (flux : 4.999 ≤ F) (hm : μ ∈ Icc (0 : ℝ) 1.257e-6) (he : 0 ≤ E)
    (test : F ^ 2 ≤ (1 - f / 3) * (2 * μ * E)) :
    4.999 ^ 2 ≤ (1 - f₀ / 3) * (2 * 1.257e-6 * E) := by
  have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (4.999 : ℝ)) flux 2
  apply (hs.trans test).trans
  apply mul_le_mul
  · linarith only [size]
  · linarith only [mul_le_mul_of_nonneg_right hm.2 he]
  · exact mul_nonneg (mul_nonneg (by norm_num) hm.1) he
  · linarith only [frac.2, size]

/-- Earliest possible times for a chamber enclosing either marked volume
under the nominal energy stock, in seconds measured from the same ignition. -/
theorem marked_delays {f F μ E t : ℝ} (frac : f ∈ Icc (0 : ℝ) 1)
    (flux : 4.999 ≤ F) (hm : μ ∈ Icc (0 : ℝ) 1.257e-6) (he : 0 ≤ E)
    (test : F ^ 2 ≤ (1 - f / 3) * (2 * μ * E)) (ledger : E ≤ 10.465e6 + 1.686e6 * t) :
    (0.22 ≤ f → 0.155 < t) ∧ (0.27 ≤ f → 0.271 < t) := by
  constructor <;> intro size
  · linarith only [partial_storage frac size flux hm he test, ledger]
  · linarith only [partial_storage frac size flux hm he test, ledger]

/-- On this same gate, integrate the measured reaction rate and compare the
physical field at a selected time with the closed nonrest-energy inventory. -/
theorem closed_pulse_excludes_chamber (rate : ℝ → ℝ) {t stock F μ E E₀ gain : ℝ}
    (gate : t ∈ Icc (0 : ℝ) 1.5) (hi : IntervalIntegrable rate volume 0 t)
    (cap : ∀ s ∈ Icc (0 : ℝ) t, rate s ≤ 0.0909 * stock)
    (load : 0.99966 ^ 2 * stock ≤ 0.75 ^ 2 * 5e19)
    (charge : gain ≤ 4110 * 1.602176634e-16 * ∫ s in (0 : ℝ)..t, rate s)
    (initial : E₀ ≤ 12e6) (ledger : E ≤ E₀ + gain) (he : 0 ≤ E)
    (flux : 4.999 ≤ F) (hm : μ ≤ 1.257e-6) : ¬ 3 * F ^ 2 ≤ 4 * μ * E :=
  no_full_chamber_on_gate gate.2 initial
    (charged_gain gate.1 (stock_per_volume load).le (burn_count rate gate.1 hi cap) charge)
    ledger he flux hm

end PlasmaLean.Design.ChamberFluxEnergy
