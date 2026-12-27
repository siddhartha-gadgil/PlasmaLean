/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesSupport
public import PlasmaLean.Design.CircularMovingGraphRelMildPath
public import TauCeti.Analysis.ODE.Gronwall.Integrable
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothReal

/-! # Exterior cutoff and current reality for mild transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight.Species
open Fields Set MeasureTheory Filter Topology
open scoped ENNReal

open MaxwellGroup


open Metric
open scoped NNReal

open Mild

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (D H : Field)
  {s t ρ T : ℝ} (a : Space) (R : ℝ)
  {F : ℝ → Total → Total} {K : ℝ≥0} {x₀ : Total} {f : ℝ → Total}

theorem tail_carry (hr : 0 ≤ ρ) (h : s ≤ t) (w : Total) :
    ‖tail a (R+t) (carry (transport m q pm D H 1) ρ s t w)‖ ≤ ‖tail a (R+s) w‖ := by
  let U := transport m q pm D H 1 s t
  have j := transport_ball m q pm D H 1 (s:=s) (t:=t) (T:=t-s)
    (abs_of_nonneg (sub_nonneg.mpr h)).le _ (remove_tail a (R+s) w)
  rw [show R+s+(t-s) = R+t by ring] at j
  have eq := (tail_zero _ _ _).mpr j
  rw [map_sub,map_sub,sub_eq_zero] at eq
  rw [carried,map_smul,norm_smul,eq]
  have b : ‖WaveZone.survival ρ t s‖ ≤ 1 := by
    rw [WaveZone.survival,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    nlinarith
  refine (mul_le_of_le_one_left (norm_nonneg _) b).trans ?_
  exact (tail_le a (R+t) (U (tail a (R+s) w))).trans_eq (U.norm_map _)

theorem streaming : Streaming (transport m q pm D H 1) :=
  ⟨transport_self m q pm D H 1, transport_trans m q pm D H 1,
    transport_continuous m q pm D H 1 (by simp)⟩

theorem tail_inequality (hr : 0 ≤ ρ) (g : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖tail a (R+s) (F s w)‖ ≤ K * ‖tail a (R+s) w‖)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ‖tail a (R+t) (f t)‖ ≤ 0 + K * ∫ s in (0:ℝ)..t, ‖tail a (R+s) (f s)‖ := by
  have c := ((streaming m q pm D H).carry_cont ρ).comp
    (continuous_id.prodMk (continuous_const (y:=t) |>.prodMk (g.along u.cont)))
  simp only [Function.comp_def, id_eq] at c
  have i := c.intervalIntegrable (μ := volume) 0 t
  rw [u.equation t ht,map_add,← (tail a (R+t)).intervalIntegral_comp_comm i]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := tail_carry m q pm D H a R hr ht.1 x₀
    rwa [add_zero,(tail_zero _ _ _).mpr off,norm_zero] at h
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _
    (((tail_joint a R u.cont).const_mul (K:ℝ)).intervalIntegrable ..)
  exact ae_of_all _ fun s hs =>
    (tail_carry m q pm D H a R hr hs.2 _).trans
      (loc s ⟨hs.1.le,hs.2.trans ht.2⟩ (f s))

theorem mild_tail (hr : 0 ≤ ρ) (g : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total, ‖tail a (R+s) (F s w)‖ ≤ K * ‖tail a (R+s) w‖)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+t) → f t z = 0 := by
  have e : ∀ s ∈ Icc 0 T, ‖tail a (R+s) (f s)‖ ≤
      0 + K * ∫ r in (0:ℝ)..s, ‖tail a (R+r) (f r)‖ :=
    fun _ hs => tail_inequality m q pm D H a R hr g loc off u hs
  have z := TauCeti.le_mul_exp_of_le_add_mul_integral
    (tail_joint a R u.cont).continuousOn.integrableOn_Icc K.val_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono e) ht (e t ht)
  rw [zero_mul] at z
  exact (tail_zero _ _ _).mp (norm_le_zero_iff.mp z)

/-- The gain may redistribute momenta and species arbitrarily, provided
it cannot create particles outside an occupied spatial ball. -/
theorem mild_support (hr : 0 ≤ ρ) (g : Gain F K T)
    (loc : ∀ s ∈ Icc 0 T, ∀ w : Total,
      (∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+s) → w z = 0) →
        ∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+s) → F s w z = 0)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    (∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+t) → f t z = 0) ∧
      ∀ᵐ x, x ∉ closedBall a (R+t) → current m q pm (f t) x = 0 := by
  have h := mild_tail m q pm D H a R hr g
    (fun s hs => tail_lip a (R+s) (g.lip s hs) (loc s hs)) off u ht
  exact ⟨h,current_support m q pm _ h⟩
