/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainPower

/-! # Ten-second autonomous retained-helium pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch


/-- All quantities are per initial electron. The absorbed startup cost is
50 keV with no flat-top input. The gain uses nuclear release, with no
electrical conversion or export assumption. -/
structure Pulse {T : ℝ} (hT : T ∈ Icc 15 15.01) (q : ℝ)
    (u v : ℝ → Space → ℝ) (y : ℝ → Stock) : Prop where
  depletion : Depletion (law hT) (law hT) q 10 (kernel T) u v
  launch : Launch (law hT) (capped T)
  initial : (y 0).b = 0 ∧ (y 0).fast = 0 ∧ (y 0).ash = 0 ∧
    (y 0).WF = 0 ∧ (y 0).lost = 0 ∧ (y 0).u = 22.5
  scale : ∀ t ∈ I, (y t).N = 100*q
  rate : ∀ t ∈ I, (y t).R = eventRate (law hT) (law hT) q (kernel T) u v t
  power : ∀ t ∈ I, (y t).Y = spent (law hT) (law hT) q (kernel T) u v (daughter T) t
  cost : ∀ t ∈ I, (y t).L = spent (law hT) (law hT) q (kernel T) u v
    (fun z => capped T z.1 + capped T z.2) t
  dynamics : ∀ t ∈ I, Dynamics y t
  bounds : ∀ t ∈ I, (y t).Bounds
  counts : ∀ t ∈ I, (∫ z, u t z ∂law hT) = 2*(y t).fuel ∧
    (∫ z, v t z ∂law hT) = 2*(y t).fuel
  temps : ∀ t ∈ I, 11.4 < 2/3 * ((∫ z, capped T z * u t z ∂law hT) / (∫ z, u t z ∂law hT)) ∧
    11.4 < 2/3 * ((∫ z, capped T z * v t z ∂law hT) / (∫ z, v t z ∂law hT)) ∧
    10.3 < 2*(y t).u/3 ∧ 2*(y t).u/3 < 18.2
  pressure : ∀ t ∈ I, (2:ℝ)/3 * (fuelEnergy (law hT) (capped T) u t +
    fuelEnergy (law hT) (capped T) v t + (y t).WF + 22.5*(y t).ash + (y t).u) = 30
  available : ∀ t ∈ I, 0.00074*t ≤ 3500*(y t).b - ∫ s in (0:ℝ)..t, 4*(y s).WF
  burn : 0.04644977 < (y 10).b
  gain : 16.34 < 17589*(y 10).b / 50

variable {T q t : ℝ} {hT : T ∈ Icc 15 15.01}
  {u v : ℝ → Space → ℝ} {x : ℝ → State} (c : Original hT q u v x)
include c

theorem sharp_burn : 0.04644977 < (x 10).b := by
  let B := fun s : ℝ => 0.005715 / 0.043 * (1 - Real.exp (-0.043*s))
  have d (s : ℝ) : HasDerivAt B (0.005715 * Real.exp (-0.043*s)) s := by
    convert ((((hasDerivAt_id' s).const_mul (-0.043)).exp.const_sub 1).const_mul
      (0.005715 / 0.043)) using 1
    ring
  have ie : IntervalIntegrable (fun s : ℝ => 0.005715 * Real.exp (-0.043*s)) volume 0 10 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hg := initial_sharp c.d (nominal_squares hT)
  have l := intervalIntegral.integral_mono_on c.d.duration.1 ie c.burn (fun s hs => by
    rw [c.reaction s hs]
    exact Bath.Burn.rate_floor c.d hg hs)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => (c.rates s (by rwa [uIcc_of_le c.d.duration.1] at hs)).burn) c.burn
  rw [r,c.initial.1,sub_zero,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) ie,show B 0 = 0 by simp [B],sub_zero] at l
  have a := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.43) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have e : Real.exp (-0.043*10) ≤ 1/Real.exp 0.43 := by
    rw [show (-0.043:ℝ)*10 = -0.43 by norm_num,Real.exp_neg,one_div]
  have z := (le_div_iff₀ (Real.exp_pos _)).mp e
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (-0.043*10)).le
  refine lt_of_lt_of_le ?_ l
  unfold B
  norm_num at z b ⊢
  linarith only [z,b]

theorem availability (ht : t ∈ I) :
    0.00074*t ≤ 3500*(x t).b - ∫ s in (0:ℝ)..t, 4*(x s).WF := by
  have p := nominal_deposit_sharp hT c.d c.empty.2
    (fun r hr => by rw [← c.alpha r hr]; exact (c.rates r hr).stock) ht
  have sub : Icc 0 t ⊆ I := Icc_subset_Icc_right ht.2
  have i := (c.d.continuous_eventRate.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1
  have e : (∫ s in (0:ℝ)..t, eventRate (law hT) (law hT) q (kernel T) u v s) =
      (x t).b-(x 0).b := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ i
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    rw [← c.reaction s (sub hs)]
    exact (c.rates s (sub hs)).burn
  erw [e,c.initial.1,sub_zero] at p
  exact p


theorem of_original : Pulse hT q u v (project ∘ x) := by
  have b := sharp_burn c
  refine ⟨c.d,c.first,?_,c.scale,c.reaction,c.alpha,c.energy,
    fun s hs => dynamics (c.rates s hs) (retained_bounds c hs),fun _ hs => retained_bounds c hs,
    ?_,?_,?_,fun s hs => availability c hs,b,?_⟩
  · simp only [Function.comp_apply,project,Stock.ash,Stock.u,c.initial.1,c.initial.2.1,
      c.initial.2.2,c.empty.2]
    norm_num
  · intro s hs
    have r (t) (ht : t ∈ I) : (x t).R =
        eventRate (law hT) (law hT) q (fun z => kernel T z.swap) v u t := by
      rw [c.reaction t ht,Depletion.flip_rate]
    rw [c.d.count c.source c.reaction hs,c.d.flip.count c.source r hs]
    simp only [Function.comp_apply,Stock.fuel,project]
    constructor <;> ring
  · intro s hs
    obtain ⟨_,_,a,e,_⟩ := (c.performance (by norm_num)).2.1 s hs
    have z := (retained_bounds c hs).temp
    simp only [Function.comp_apply]
    exact ⟨a,e,by linarith [z.1],by linarith [z.2]⟩
  · intro s hs
    rw [c.remaining hs]
    simp only [Function.comp_apply,Stock.u,project]
    ring
  · change 16.34 < 17589*(x 10).b / 50
    linarith

omit c in
/-- The same calibrated launch and microscopic collision law serve all
reference densities, in particular the two populations at 1 and 0.9. -/
theorem nominal_pulse :
    ∃ T, ∃ hT : T ∈ Icc (15:ℝ) 15.01, ∀ q ∈ Icc (0.009:ℝ) 0.01,
      ∃ u v y, Pulse hT q u v y := by
  obtain ⟨T,hT,l⟩ := window_launch
  obtain ⟨m,b,r,z,e⟩ := Bosch.moments nominal_mass.hd nominal_mass.ht hT accept_gate
    (c:=52002) (by norm_num) nominal_reduced
  refine ⟨T,hT,?_⟩
  intro q hq
  obtain ⟨u,v,x,cell⟩ := exists_cell hq (S:=10) (by norm_num) m b r z l l e
    (alphaMean_measurable D Tm T A N) (alphaMean_range D Tm T A N)
  exact ⟨u,v,project ∘ x,of_original cell⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
