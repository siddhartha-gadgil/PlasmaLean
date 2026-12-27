/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReservePower
public import PlasmaLean.Design.CircularMovingGraphRelThermalController

/-! # Homogeneous product and loss inventories for the pressure controller -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn


/-- Rates per initial electron during the calibrated ten-second burn. -/
structure Rates where
  rate : ℝ → ℝ
  power : ℝ → ℝ
  pressure : ℝ → ℝ
  loss : ℝ → ℝ
  cR : ContinuousOn rate (Icc 0 10)
  cY : ContinuousOn power (Icc 0 10)
  cU : ContinuousOn pressure (Icc 0 10)
  cL : ContinuousOn loss (Icc 0 10)
  intensity : ∀ t ∈ Icc 0 10, rate t ∈ Ioo 0.0037 0.00652
  cumulative : ∀ t ∈ Icc (0:ℝ) 10, (∫ s in (0:ℝ)..t, rate s) < 0.0652
  bounds : ∀ t ∈ Icc 0 10, power t ≤ 3590*0.00652 ∧
    3556*rate t ≤ pressure t ∧ pressure t ≤ power t ∧
    7.99*rate t ≤ loss t ∧ loss t ≤ 400*rate t ∧ loss t ≤ 181/400

/-- Actual time-dependent inventories. The retained slow ash number
is the difference between cumulative and fast counts. -/
structure Stocks (r : Rates) where
  burn : ℝ → ℝ
  fast : ℝ → ℝ
  energy : ℝ → ℝ
  weight : ℝ → ℝ
  lost : ℝ → ℝ
  zb : burn 0 = 0
  zf : fast 0 = 0
  ze : energy 0 = 0
  zw : weight 0 = 0
  zl : lost 0 = 0
  db : ∀ t ∈ Icc 0 10, HasDerivAt burn (r.rate t) t
  df : ∀ t ∈ Icc 0 10, HasDerivAt fast (r.rate t-3*fast t) t
  de : ∀ t ∈ Icc 0 10, HasDerivAt energy (r.power t-3*energy t) t
  dw : ∀ t ∈ Icc 0 10, HasDerivAt weight (r.pressure t-3*weight t) t
  dl : ∀ t ∈ Icc 0 10, HasDerivAt lost (r.loss t) t

theorem stocks_exist (r : Rates) : Nonempty (Stocks r) := by
  have p : (0:ℝ) ≤ 10 := by norm_num
  obtain ⟨b,zb,_,db⟩ := reservoir_exists 0 p r.cR
  obtain ⟨f,zf,_,df⟩ := reservoir_exists 3 p r.cR
  obtain ⟨e,ze,_,de⟩ := reservoir_exists 3 p r.cY
  obtain ⟨w,zw,_,dw⟩ := reservoir_exists 3 p r.cU
  obtain ⟨l,zl,_,dl⟩ := reservoir_exists 0 p r.cL
  simp only [zero_mul,sub_zero] at db dl
  exact ⟨⟨b,f,e,w,l,zb,zf,ze,zw,zl,db,df,de,dw,dl⟩⟩

namespace Stocks

variable {r : Rates} {t : ℝ} (s : Stocks r)

private theorem accumulate {x f : ℝ → ℝ} (z : x 0 = 0)
    (dx : ∀ t ∈ Icc 0 10, HasDerivAt x (f t) t)
    (c : ContinuousOn f (Icc 0 10)) (h : t ∈ Icc 0 10) :
    x t = ∫ u in (0:ℝ)..t, f u := by
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := x)
    (fun u hu => dx u (sub (by rwa [uIcc_of_le h.1] at hu)))
    ((c.mono sub).intervalIntegrable_of_Icc (μ := volume) h.1)
  rwa [z,sub_zero,eq_comm] at a

theorem events (h : t ∈ Icc 0 10) : s.burn t = ∫ u in (0:ℝ)..t, r.rate u :=
  accumulate s.zb s.db r.cR h

theorem removal (h : t ∈ Icc 0 10) : s.lost t = ∫ u in (0:ℝ)..t, r.loss u :=
  accumulate s.zl s.dl r.cL h

private theorem nonneg {x f : ℝ → ℝ} (z : x 0 = 0)
    (dx : ∀ t ∈ Icc 0 10, HasDerivAt x (f t - 3*x t) t)
    (p : ∀ t ∈ Icc 0 10, 0 ≤ f t) (h : t ∈ Icc 0 10) :
    0 ≤ x t := by
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2
  simpa only [zero_div,zero_mul] using stock_comparison (by norm_num : (0:ℝ) < 3)
    z h.1 (Y := f) (fun u hu => dx u (sub hu)) (fun u hu => p u (sub hu))

private theorem cap {x f : ℝ → ℝ} {B : ℝ} (b : 0 ≤ B) (z : x 0 = 0)
    (dx : ∀ t ∈ Icc 0 10, HasDerivAt x (f t - 3*x t) t)
    (p : ∀ t ∈ Icc 0 10, f t ≤ B) (h : t ∈ Icc 0 10) :
    3*x t ≤ B := by
  have e := stock_comparison (W := fun u => -x u) (Y := fun u => -f u)
    (c := 3) (a := -B) (by norm_num) (by simp [z]) h.1 (fun u hu => by
      convert (dx u (Icc_subset_Icc_right h.2 hu)).neg using 1
      ring) (fun u hu => neg_le_neg (p u (Icc_subset_Icc_right h.2 hu)))
  linarith only [e,mul_nonneg b (Real.exp_pos (-(3*t))).le]

/-- A nonnegative source in a cumulative balance gives a nonnegative stock. -/
private theorem rising {x f : ℝ → ℝ} (z : x 0 = 0)
    (dx : ∀ t ∈ Icc 0 10, HasDerivAt x (f t) t)
    (p : ∀ t ∈ Icc 0 10, 0 ≤ f t) (h : t ∈ Icc 0 10) :
    0 ≤ x t := by
  have m : MonotoneOn x (Icc 0 10) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun u hu => (dx u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (dx u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(dx u (interior_subset hu)).deriv]
      exact p u (interior_subset hu)
  simpa only [z] using m (left_mem_Icc.mpr (h.1.trans h.2)) h h.1

/-- The fast, slow and cumulative particle stocks are consistent at all times. -/
theorem counts (h : t ∈ Icc 0 10) :
    3*s.fast t ∈ Icc 0 0.00652 ∧ s.fast t ≤ s.burn t ∧ s.burn t < 0.0652 := by
  have pos : ∀ u ∈ Icc 0 10, 0 ≤ s.fast u := fun _ hu =>
    nonneg s.zf s.df (fun v hv => le_trans (by norm_num) (r.intensity v hv).1.le) hu
  refine ⟨⟨by linarith only [pos _ h],cap (by norm_num) s.zf s.df
    (fun _ hu => (r.intensity _ hu).2.le) h⟩,sub_nonneg.mp ?_,?last⟩
  case last => rw [s.events h]; exact r.cumulative _ h
  exact rising (x := fun u => s.burn u-s.fast u) (f := fun u => 3*s.fast u)
    (by simp [s.zb,s.zf]) (fun u hu => by
      convert (s.db u hu).sub (s.df u hu) using 1; ring)
    (fun u hu => by linarith only [pos u hu]) h

theorem transferred (h : t ∈ Icc 0 10) :
    0 ≤ s.weight t ∧ s.weight t ≤ s.energy t ∧ 3*s.energy t ≤ 3590*0.00652 ∧
    22.5*s.fast t ≤ s.energy t := by
  refine ⟨nonneg s.zw s.dw (fun u hu => ?_) h,sub_nonneg.mp ?_,
    cap (by norm_num) s.ze s.de (fun u hu => (r.bounds u hu).1) h,sub_nonneg.mp ?_⟩
  · linarith only [(r.intensity u hu).1,(r.bounds u hu).2.1]
  · exact nonneg (x := fun u => s.energy u-s.weight u)
      (f := fun u => r.power u-r.pressure u) (by simp [s.ze,s.zw]) (fun u hu => by
        convert (s.de u hu).sub (s.dw u hu) using 1; ring)
      (fun _ hu => sub_nonneg.mpr (r.bounds _ hu).2.2.1) h
  · exact nonneg (x := fun u => s.energy u-22.5*s.fast u)
      (f := fun u => r.power u-22.5*r.rate u) (by simp [s.ze,s.zf]) (fun u hu => by
        convert (s.de u hu).sub ((s.df u hu).const_mul 22.5) using 1; ring)
      (fun u hu => by
        linarith only [(r.intensity u hu).1,(r.bounds u hu).2.1,(r.bounds u hu).2.2.1]) h

/-- Fuel pressure lost to collisions, controlled by the same event count. -/
theorem lost_bounds (h : t ∈ Icc 0 10) :
    s.lost t ∈ Icc (7.99*s.burn t) (181/40) := by
  refine ⟨sub_nonneg.mp ?_,?_⟩
  · exact rising (x := fun u => s.lost u-7.99*s.burn u) (f := fun u => r.loss u-7.99*r.rate u)
      (by simp [s.zb,s.zl]) (fun u hu => (s.dl u hu).sub ((s.db u hu).const_mul _))
      (fun u hu => sub_nonneg.mpr (r.bounds u hu).2.2.2.1) h
  have a := rising (x := fun u => (181/400)*u-s.lost u) (f := fun u => 181/400-r.loss u)
    (by simp [s.zl]) (fun u hu => by
      convert ((hasDerivAt_id' u).const_mul (181/400)).sub (s.dl u hu) using 1; ring)
    (fun u hu => sub_nonneg.mpr (r.bounds u hu).2.2.2.2.2) h
  linarith only [a,h.2]

/-- The scalars used to enforce constant pressure, constructed from the
solutions of the stock equations. -/
def state {U A : ℝ} (p : U ∈ Ioc (22.49:ℝ) 22.5)
    (a : A ∈ Icc (0:ℝ) 22.5) (h : t ∈ Icc 0 10) : PressureStock where
  launchFuel := U
  burn := s.burn t
  loss := s.lost t
  ash := s.burn t-s.fast t
  ashMean := A
  fast := s.weight t
  launch_bound := p
  events := ⟨by linarith only [(s.counts h).1.1,(s.counts h).2.1],(s.counts h).2.2⟩
  removed := s.lost_bounds h
  retained := ⟨sub_nonneg.mpr (s.counts h).2.1,by linarith only [(s.counts h).1.1]⟩
  ash_bound := a
  fast_bound := ⟨(s.transferred h).1,by
    linarith only [(s.transferred h).2.1,(s.transferred h).2.2.1]⟩

end Stocks

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
