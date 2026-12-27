/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazardDeposit

/-! # Alpha reserve with relativistic birth excess and a slower clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

theorem reserve_chord (ht : t ∈ Icc (0:ℝ) 10) :
    118*t ≤ 3560/3*(1-Real.exp (-(3*t))) := by
  have w := convexOn_exp.2 (Set.mem_univ (-30:ℝ)) (Set.mem_univ 0)
    (by linarith [ht.1] : 0 ≤ t/10) (by linarith [ht.2] : 0 ≤ 1-t/10) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at w
  rw [show t/10*(-30) = -(3*t) by ring] at w
  have e : Real.exp (-30) ≤ 0.001 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have m := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 30) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at m
    linarith
  linarith only [w,ht.1,mul_le_mul_of_nonneg_left e ht.1]

theorem reserve_floor (d : Depletion μ ν q S k u v)
    {W Y : ℝ → ℝ} (init : W 0 = 0)
    (ode : ∀ r ∈ Icc 0 S, HasDerivAt W (Y r - 3*W r) r)
    (lo : ∀ r ∈ Icc 0 S, 3560*eventRate μ ν q k u v r ≤ Y r)
    (ht : t ∈ Icc 0 S) :
    118*t*eventRate μ ν q k u v t ≤ W t := by
  have sub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  refine le_trans ?_ (stock_comparison (a:=3560*eventRate μ ν q k u v t)
    (by norm_num : (0:ℝ) < 3) init ht.1 (fun _ hr => ode _ (sub hr)) ?_)
  · linarith only [mul_le_mul_of_nonneg_right (reserve_chord
      ⟨ht.1,ht.2.trans d.duration.2⟩) (rate_pos d ht).le]
  · intro r hr
    exact le_trans (mul_le_mul_of_nonneg_left
      (rate_compare d le_rfl (sub hr) ht hr.2).1 (by norm_num)) (lo r (sub hr))


/-- Rescale the birth excess to reuse the integrated log-survival bound.
The second moment may be about any fixed center. -/
theorem rescaled_excess {ρ : Measure X} {w H : X → ℝ}
    (iw : Integrable w ρ) (nw : ∀ z, 0 ≤ w z) (pos : 0 < ∫ z, w z ∂ρ)
    (mh : Measurable H) (range : ∀ z, H z ∈ Icc (3560:ℝ) 3900)
    (mean : (∫ z, w z*(H z-3500) ∂ρ) ≤ 90 * ∫ z, w z ∂ρ)
    {c : ℝ} (second : (∫ z, w z*(H z-3500-c)^2 ∂ρ) ≤ 500 * ∫ z, w z ∂ρ) :
    ∃ m, LaunchExcess ρ w (fun z => 0.767*(H z-3500)) m := by
  let ξ := fun z => H z - 3500
  let Z := ∫ z, w z ∂ρ
  let a := (∫ z, w z*ξ z ∂ρ)/Z
  have mz : Measurable ξ := mh.sub measurable_const
  have r (z) : ξ z ∈ Icc (0:ℝ) 400 := by
    unfold ξ
    constructor <;> linarith only [(range z).1,(range z).2]
  have b (z) : ‖ξ z‖ ≤ 400 := by
    rw [Real.norm_of_nonneg (r z).1]
    exact (r z).2
  have i := iw.mul_bdd mz.aestronglyMeasurable (ae_of_all _ b)
  have pz : 0 < Z := pos
  have l : 0 ≤ a := div_nonneg
    (integral_nonneg (fun z => mul_nonneg (nw z) (r z).1)) pos.le
  have hi : a ≤ 90 := (div_le_iff₀ pz).mpr mean
  have e : (∫ z, w z*ξ z ∂ρ) = a*Z := (div_mul_cancel₀ _ pz.ne').symm
  refine ⟨0.767*a,⟨by linarith only [l],by linarith only [hi]⟩,?_,
    measurable_const.mul mz,?_,?_⟩
  · intro z
    change 0.767*ξ z ∈ _
    constructor <;> linarith only [(r z).1,(r z).2]
  · change (∫ z, w z*(0.767*ξ z-0.767*a) ∂ρ) = 0
    simp_rw [show ∀ z, w z*(0.767*ξ z-0.767*a) =
      0.767*(w z*ξ z) - 0.767*a*w z from fun _ => by ring]
    rw [integral_sub (i.const_mul _) (iw.const_mul _),integral_const_mul,
      integral_const_mul,e]
    unfold Z
    ring
  have j : Integrable (fun z => w z*(ξ z-c)^2) ρ := by
    apply iw.mul_bdd ((mz.sub measurable_const).pow_const 2).aestronglyMeasurable
      (c := (400+‖c‖)^2)
    filter_upwards with z
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (b z) le_rfl)) 2
  let B := 2*(0.767:ℝ)^2*(c-a)
  let C := (0.767:ℝ)^2*(a^2-c^2)-300
  have ibc : Integrable (fun z => B*(w z*ξ z)+C*w z) ρ :=
    (i.const_mul B).add (iw.const_mul C)
  change (∫ z, w z*((0.767*ξ z-0.767*a)^2-300) ∂ρ) ≤ 0
  simp_rw [show ∀ z, w z*((0.767*ξ z-0.767*a)^2-300) =
      0.767^2*(w z*(ξ z-c)^2)+(B*(w z*ξ z)+C*w z) from fun _ => by unfold B C; ring]
  rw [integral_add (j.const_mul _) ibc,integral_add (i.const_mul _) (iw.const_mul _)]
  simp only [integral_const_mul,e]
  change (∫ z, w z*(ξ z-c)^2 ∂ρ) ≤ 500*Z at second
  change 0.767^2*_+(B*(a*Z)+C*Z) ≤ 0
  unfold B C
  linarith only [second,pz,mul_nonneg (sq_nonneg (a-c)) pz.le]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
