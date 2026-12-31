/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Step

/-! # A fixed strip and geometric Newton schedule -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

def stride (n : ℕ) := (1/2 : ℝ)^n
def width (s : ℝ) (n : ℕ) := s/2 + (s/2)*stride n
def shrink (s : ℝ) (n : ℕ) := (s/16) * stride n
def errors (e : ℝ) (n : ℕ) := e * (stride n)^26
def price (η ρ K : ℝ) := stepPrice η (ρ/2) (2*K)
def factor (η ρ K s : ℝ) := price η ρ K / (s/16)^12

def threshold (η ρ K s : ℝ) :=
  min (allowance η (ρ/2) (2*K) * (s/16)^12)
    (min ((s/16)^24 * (1/2)^26 / price η ρ K)
      (margin ρ K / (2*factor η ρ K s)))

theorem price_pos (η ρ K : ℝ) : 0 < price η ρ K := step_pos _ _ _
theorem factor_pos (η ρ K : ℝ) {s : ℝ} (p : 0 < s) : 0 < factor η ρ K s :=
  div_pos (price_pos _ _ _) (by positivity)

theorem threshold_pos (η : ℝ) {ρ K s : ℝ} (p : 0 < ρ) (k : 1 ≤ K) (q : 0 < s) :
    0 < threshold η ρ K s := by
  have a := allowance_pos η (half_pos p) (show 1 ≤ 2*K by linarith)
  have b := price_pos η ρ K
  have d := factor_pos η ρ K q
  have m := margin_pos p k
  unfold threshold
  positivity

theorem stride_pos (n : ℕ) : 0 < stride n := pow_pos (by norm_num) n
theorem stride_le (n : ℕ) : stride n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem stride_next (n : ℕ) : stride (n+1) = stride n * (1/2) := pow_succ _ _

theorem narrower (s : ℝ) (n : ℕ) : width s (n+1) = width s n - 4*shrink s n := by
  unfold width shrink
  rw [stride_next]
  ring

theorem vanish (e : ℝ) : Tendsto (errors e) atTop (𝓝 0) := by
  have t : Tendsto stride atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold errors
  simpa using (t.pow 26).const_mul e

/-- All scheduling data precede the Hamiltonian and lift. -/
structure Course where
  η : ℝ
  ρ : ℝ
  K : ℝ
  ω : ℝ
  s : ℝ
  e : ℝ
  diophantine : η ∈ Ioc (0:ℝ) (1/2)
  positive : 0 < ρ
  one : 1 ≤ K
  bounded : |ω| ≤ K
  good : ω ∈ retained η 3
  stripSize : s ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ e
  small : e ≤ threshold η ρ K s

namespace Course
variable (d : Course)

theorem floor (n : ℕ) : d.s/2 ≤ width d.s n :=
  le_add_of_nonneg_right (mul_nonneg (half_pos d.stripSize.1).le (stride_pos n).le)

theorem left (n : ℕ) : width d.s n ≤ d.s := by
  unfold width
  linarith [mul_le_of_le_one_right (half_pos d.stripSize.1).le (stride_le n)]

theorem decreased (n : ℕ) : 0 < shrink d.s n :=
  mul_pos (div_pos d.stripSize.1 (by norm_num)) (stride_pos n)

theorem narrower' (n : ℕ) : width d.s (n+1) ≤ width d.s n := by
  rw [narrower]
  linarith [d.decreased n]

def test (n : ℕ) : Test where
  η := d.η
  ρ := d.ρ/2
  K := 2*d.K
  ω := d.ω
  s := width d.s n
  δ := shrink d.s n
  e := errors d.e n
  diophantine := d.diophantine
  positive := half_pos d.positive
  one := by linarith [d.one]
  bounded := by linarith [d.one,d.bounded]
  good := d.good
  width := (d.left n).trans d.stripSize.2
  pos := d.decreased n
  small := by
    have p := d.floor (n+1)
    rw [narrower] at p
    linarith [d.stripSize.1]
  nonneg := mul_nonneg d.nonneg (pow_nonneg (stride_pos _).le _)

def cost (n : ℕ) := factor d.η d.ρ d.K d.s * d.e * stride n
def spent (n : ℕ) := ∑ i ∈ Finset.range n, d.cost i

theorem nonneg_cost (n : ℕ) : 0 ≤ d.cost n :=
  mul_nonneg (mul_nonneg (factor_pos _ _ _ d.stripSize.1).le d.nonneg) (stride_pos n).le

theorem summable : Summable d.cost :=
  (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left _

theorem total (n : ℕ) : d.spent n ≤ 2*factor d.η d.ρ d.K d.s*d.e := by
  refine (d.summable.sum_le_tsum (Finset.range n) fun i _ => d.nonneg_cost i).trans ?_
  unfold cost stride
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

theorem safe : 2*factor d.η d.ρ d.K d.s*d.e ≤ margin d.ρ d.K := by
  have a := d.small.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [mul_comm]
  exact (le_div_iff₀ (mul_pos two_pos (factor_pos _ _ _ d.stripSize.1))).mp a

end Course

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
