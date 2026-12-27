/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSymmetryGain

/-! # Kinetic translation symmetry in a shrinking ball -/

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

open RelJump

variable {q : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
    (a : Source q T ρ M N P G) {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

def diff (y : Space) : Total →L[ℝ] Total := move y - ContinuousLinearMap.id ℝ Total

variable (pd : 0 < δ) {m : Fin 6 → ℝ} (pm : ∀ i, 0 < m i)
    (D H : Field) (y : Space) (R : ℝ)
    (e : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (R-s), D.val s (x+y) = D.val s x)
    (b : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (R-s), H.val s (x+y) = H.val s x)
    {x₀ : Total} {f : ℝ → Total}
    (init : ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 R → x₀ (z.1+y,z.2) = x₀ z)
    (u : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)

include a h pd e b
theorem diff_carry {s t : ℝ} (hs : 0 ≤ s) (le : s ≤ t) (ht : t ≤ T) (w : Total) :
    ‖inside 0 (R-t) (diff y (carry (transport m q pm D H 1) (ρ+δ⁻¹) s t w))‖ ≤
    ‖inside 0 (R-s) (diff y w)‖ := by
  change ‖inside 0 (R-t) (move y _ - carry (transport m q pm D H 1) (ρ+δ⁻¹) s t w)‖ ≤ _
  rw [map_sub,shift_carry pm D H y R e b q hs le ht,← map_sub,← map_sub]
  exact inside_carry m q pm D H 0 R (a.bounded h pd).loss le _

include init u
theorem diff_bound {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖inside 0 (R-t) (diff y (f t))‖ ≤
      0 + bound a h δ * ∫ s in (0:ℝ)..t, ‖inside 0 (R-s) (diff y (f s))‖ := by
  have g := gain a h δ
  have c := ((streaming m q pm D H).carry_cont (ρ+δ⁻¹)).comp
    (continuous_id.prodMk (continuous_const (y:=t) |>.prodMk (g.along u.cont)))
  simp only [Function.comp_def, id_eq] at c
  have i := c.intervalIntegrable (μ := volume) 0 t
  have j := ((diff y).continuous.comp c).intervalIntegrable (μ := volume) 0 t
  simp only [Function.comp_def] at j
  rw [u.equation t ht,map_add,← (diff y).intervalIntegral_comp_comm i,map_add,
    ← (inside 0 (R-t)).intervalIntegral_comp_comm j]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have q₀ := diff_carry a h pd pm D H y R e b le_rfl ht.1 ht.2 x₀
    have z : inside 0 R (diff y x₀) = 0 := by
      apply (inside_zero ..).mpr
      filter_upwards [init,move_ae y x₀,Lp.coeFn_sub (move y x₀) x₀] with z m v g h
      change (move y x₀ - x₀) z = 0
      rw [g,Pi.sub_apply,v,sub_eq_zero]
      exact m h
    rwa [sub_zero,z,norm_zero] at q₀
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
    (((inside_joint 0 R ((diff y).continuous.comp u.cont)).const_mul (bound a h δ : ℝ)).intervalIntegrable ..)
  refine ae_of_all _ fun s hs =>
    (diff_carry a h pd pm D H y R e b hs.1.le hs.2 ht.2 _).trans ?_
  change ‖inside 0 (R-s) (move y (a.gain h δ s (f s)) - a.gain h δ s (f s))‖ ≤ _
  rw [gain_move]
  exact gain_inside a h δ ⟨hs.1.le,hs.2.trans ht.2⟩ _ _ _

/-- An exact transverse period persists in a cone up to its time endpoint. -/
theorem symmetry {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ᵐ z ∂ν, z.1 ∈ closedBall 0 (R-t) → f t (z.1+y,z.2) = f t z) ∧
    ∀ᵐ x, x ∈ closedBall 0 (R-t) → current m q pm (f t) (x+y) = current m q pm (f t) x := by
  have k := fun s hs => diff_bound a h pd pm D H y R e b init u (t := s) hs
  have d := TauCeti.le_mul_exp_of_le_add_mul_integral
    (inside_joint 0 R ((diff y).continuous.comp u.cont)).continuousOn.integrableOn_Icc
    (bound a h δ).val_nonneg ((ae_restrict_mem measurableSet_Icc).mono k) ht (k t ht)
  rw [zero_mul] at d
  have j := (inside_zero ..).mp (norm_le_zero_iff.mp d)
  have a : ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 (R-t) → f t (z.1+y,z.2) = f t z := by
    filter_upwards [j,move_ae y (f t),Lp.coeFn_sub (move y (f t)) (f t)] with z l m p i
    have w : (move y (f t) - f t) z = 0 := l i
    rw [p,Pi.sub_apply,m,sub_eq_zero] at w
    exact w
  refine ⟨a,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod a,current_eq m q pm (f t),
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (current_eq m q pm (f t))]
    with x i j l s
  rw [j,l]
  apply integral_congr_ae
  filter_upwards [i] with z v
  exact congrArg (· • Species.weight m q z) (v s)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
