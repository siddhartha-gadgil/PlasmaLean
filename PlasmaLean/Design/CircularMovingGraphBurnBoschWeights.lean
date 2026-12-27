/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschExp
public import Mathlib.Analysis.Real.Pi.Bounds
public import PlasmaLean.Design.CircularMovingGraphBurnPanelLaunch

/-! # Squared speed factors and Maxwellian weights on the reaction grid -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


/-- The energy grid is in keV. The four panel outputs use ten decimal places. -/
noncomputable def node (i : ℕ) : ℝ := (i:ℝ)/16
def digit (n : ℕ) : Ratio := ⟨n,10^10⟩
noncomputable def out (n : ℕ) : ℝ := (digit n).value

lemma out_eq (n : ℕ) : out n = (n:ℝ)/10^10 := by norm_num [out, digit, Ratio.value]

lemma out_nn (n : ℕ) : 0 ≤ out n := Ratio.nonneg _

lemma out_le {n : ℕ} {r : Ratio} (h : (Ratio.power (digit n) 2).le r = true)
    (hr : 0 < r.d) {x : ℝ} (nx : 0 ≤ x) (lb : r.value ≤ x^2) : out n ≤ x := by
  apply le_of_sq_le_sq _ nx
  rw [out, ← Ratio.power_val]
  exact (Ratio.le_sound (by norm_num [Ratio.power, digit]) hr h).trans lb

lemma le_out {n : ℕ} {r : Ratio} (h : r.le (Ratio.power (digit n) 2) = true)
    (hr : 0 < r.d) {x : ℝ} (ub : x^2 ≤ r.value) : x ≤ out n := by
  apply le_of_sq_le_sq _ (out_nn _)
  rw [out, ← Ratio.power_val]
  exact ub.trans (Ratio.le_sound hr (by norm_num [Ratio.power, digit]) h)

/-- Squared prefactor of the gamma density at E=i/16, T=t/100, π=p/10000. -/
def baseW (i t p : ℕ) : Ratio := ⟨4*i*100^3*10000,16*t^3*p⟩

noncomputable def prefW (x t p : ℝ) := 4*x/(p*t^3)

lemma baseW_val (i t p : ℕ) :
    (baseW i t p).value = prefW (node i) (t/100) (p/10000) := by
  unfold baseW Ratio.value prefW node
  push_cast
  ring

lemma prefW_mono {x x' t t' p p' : ℝ} (hx : 0 ≤ x) (hx' : x ≤ x')
    (ht : 0 < t) (ht' : t ≤ t') (hp : 0 < p) (hp' : p ≤ p') :
    prefW x t' p' ≤ prefW x' t p := by
  have := hx.trans hx'
  have := hp.trans_le hp'
  exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)

def weightLo (i : ℕ) : Ratio :=
  (baseW i 1501 31416).times ((expLo (i+1) 240).power 2)

def weightHi (i : ℕ) : Ratio :=
  (baseW (i+1) 1500 31415).times ((expHi (100*i) (16*1501)).power 2)

lemma w_lo_pos (i : ℕ) : 0 < (weightLo i).d :=
  Nat.mul_pos (by norm_num [baseW]) (pow_pos (expLo_pos (by norm_num)) _)

lemma w_hi_pos (i : ℕ) : 0 < (weightHi i).d :=
  Nat.mul_pos (by norm_num [baseW]) (pow_pos (expHi_pos (by norm_num)) _)

lemma weight_square {E T : ℝ} (pe : 0 ≤ E) (pt : 0 < T) :
    (gammaWeight (E/T)/T)^2 = prefW E T π * exp (-(E/T))^2 := by
  rw [gammaWeight, div_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt pi_pos.le,
    Real.sq_sqrt (by positivity)]
  unfold prefW
  ring

theorem weight_sq_bounds {i : ℕ} (hi : i < 1440) {E T : ℝ}
    (ht : T ∈ Icc 15 15.01) (he : E ∈ Icc (node i) (node (i+1))) :
    (gammaWeight (E/T)/T)^2 ∈ Icc (weightLo i).value (weightHi i).value := by
  have l : 15 ≤ T := ht.1
  have u : T ≤ 15.01 := ht.2
  have pt : 0 < T := by linarith
  have pi : 0 ≤ node i := by unfold node; positivity
  have pe := pi.trans he.1
  have pi' : 0 < π := Real.pi_pos
  have lk : (100*(i:ℝ))/24016 ≤ E/T := by
    calc
      _ = node i / 15.01 := by unfold node; ring
      _ ≤ _ := div_le_div₀ pe he.1 pt u
  have uk : E/T ≤ ((i:ℝ)+1)/240 := by
    calc
      _ ≤ node (i+1)/15 := div_le_div₀ (pe.trans he.2) he.2 (by norm_num) l
      _ = _ := by unfold node; push_cast; ring
  have el := (exp_interval (x := i+1) (y := 240) (by norm_num) (by omega)).1
  have eu := (exp_interval (x := 100*i) (y := 16*1501) (by norm_num) (by omega)).2
  push_cast at el eu
  have lower := el.trans (Real.exp_le_exp.mpr (neg_le_neg uk))
  have upper := (Real.exp_le_exp.mpr (neg_le_neg lk)).trans eu
  rw [weight_square pe pt]
  unfold weightLo weightHi
  rw [Ratio.times_val, Ratio.power_val, Ratio.times_val, Ratio.power_val]
  refine ⟨mul_le_mul ?_ (pow_le_pow_left₀ (Ratio.nonneg _) lower _)
    (sq_nonneg _) (by unfold prefW; positivity),
    mul_le_mul ?_ (pow_le_pow_left₀ (Real.exp_pos _).le upper _)
      (sq_nonneg _) (Ratio.nonneg _)⟩
  · rw [baseW_val]
    exact prefW_mono pi he.1 pt (by norm_num; linarith) pi' (by norm_num; linarith [pi_lt_d4])
  · rw [baseW_val]
    exact prefW_mono pe he.2 (by norm_num) (by norm_num; linarith)
      (by norm_num) (by norm_num; linarith [pi_gt_d4])

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
