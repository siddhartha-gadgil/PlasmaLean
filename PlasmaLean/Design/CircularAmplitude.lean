/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBirthConstruction
public import PlasmaLean.Theory.Fields.CylAlgebra

/-! # Positive field amplitude preserves vacuum and angular field lines -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Control
open scoped Topology

variable {p : Poly} {L T : ℝ}

theorem amplitude_vacuum (hh : IsHarmonic p) (L : ℝ) :
    VacuumField domain (L • target p) :=
  (show VacuumField domain (target p) from PolynomialField.toroidal_vacuum 2 p hh).smul L

def angularSpeed (B : Euclid3 → Euclid3) (t : ℝ) (z : Plane) :=
  let v := B (position t z.1 z.2)
  ((1+z.1)*Axis.radial t v / angular t v,(1+z.1)*v 2 / angular t v)

theorem amplitude_angular (L t : ℝ) (v : Euclid3) :
    angular t (L • v) = L * angular t v := by
  simp [angular]
  ring

/-- The algebraic cancellation also holds for the totalized quotient at zero. -/
theorem amplitude_speed (p : Poly) (hL : 0 < L) (t : ℝ) (z : Plane) :
    angularSpeed (L • target p) t z = speed p t z := by
  have hr (v : Euclid3) : Axis.radial t (L • v) = L * Axis.radial t v := by
    simp [Axis.radial]
    ring
  simp only [angularSpeed,speed,velocity,Pi.smul_apply,amplitude_angular,hr,
    PiLp.smul_apply,smul_eq_mul]
  rw [mul_left_comm _ L,mul_div_mul_left _ _ hL.ne',
    mul_left_comm _ L,mul_div_mul_left _ _ hL.ne']

namespace Flow

theorem amplitude_solution (g : Flow p T) (hL : 0 < L) :
    ∀ᶠ z in 𝓝 (0:Plane), g.u z 0 = z ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (g.u z) (angularSpeed (L • target p) t (g.u z t)) t ∧
      0 < 1+(g.u z t).1 ∧
      L/2 < angular t ((L • target p) (position t (g.u z t).1 (g.u z t).2)) := by
  filter_upwards [g.solution] with z hz
  refine ⟨hz.1,?_⟩
  intro t ht
  obtain ⟨d,r,a⟩ := hz.2 t ht
  rw [amplitude_speed p hL,Pi.smul_apply,amplitude_angular]
  exact ⟨d,r,by linarith [mul_lt_mul_of_pos_left a hL]⟩

theorem amplitude_line (g : Flow p T) (hL : 0 < L) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc (-T) T, ∃ c : ℝ, 0 < c ∧
      HasDerivAt (fun s => position s (g.u z s).1 (g.u z s).2)
        (c • (L • target p) (position t (g.u z t).1 (g.u z t).2)) t := by
  filter_upwards [g.solution] with z hz t ht
  obtain ⟨d,r,a⟩ := hz.2 t ht
  have ha : 0 < angular t (field p (t,g.u z t)) := lt_trans (by norm_num) a
  let c := (1+(g.u z t).1)/angular t (field p (t,g.u z t))
  have hc : 0 < c := div_pos r ha
  refine ⟨c/L,div_pos hc hL,?_⟩
  rw [Pi.smul_apply,smul_smul,div_mul_cancel₀ _ hL.ne']
  change HasDerivAt _ (c • field p (t,g.u z t)) _
  rw [← show arc p (t,g.u z t) = c • field p (t,g.u z t) from PhaseData.arc_parallel ha]
  have dx : HasDerivAt (fun s => (g.u z s).1) (speed p t (g.u z t)).1 t := d.fst
  have dy : HasDerivAt (fun s => (g.u z s).2) (speed p t (g.u z t)).2 t := d.snd
  exact (((dx.const_add 1).smul (circle_deriv t)).fun_add (dy.smul_const (coordVec 2)))

end Flow
end PlasmaLean.Circular.Construction
