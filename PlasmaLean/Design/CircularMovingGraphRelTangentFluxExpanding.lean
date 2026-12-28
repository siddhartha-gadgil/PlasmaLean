/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxPulse

/-! # A uniform strip estimate on expanding stopped runs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


theorem budget_mono {p q C Z : ℝ} (pc : 0 ≤ C) (pz : 0 ≤ Z) (pp : 0 ≤ p) (le : p ≤ q)
    (e L r : ℝ) :
    LaunchCap.observedBudget C p Z L e r ≤ LaunchCap.observedBudget C q Z L e r := by
  have pq := pp.trans le
  have bd := CapLocal.ceiling_pos (charges e) pz L
  have m : volume.real (ball (0:Space) (r+1+p)) ≤ volume.real (ball (0:Space) (r+1+q)) :=
    measureReal_mono (ball_subset_ball (by linarith)) measure_ball_lt_top.ne
  have u : LaunchCap.fieldBudget C p Z L e (r+1) ≤ LaunchCap.fieldBudget C q Z L e (r+1) := by
    unfold LaunchCap.fieldBudget
    gcongr
  have v : 0 ≤ LaunchCap.fieldBudget C p Z L e (r+1) := by
    unfold LaunchCap.fieldBudget
    positivity
  unfold LaunchCap.observedBudget
  dsimp only
  gcongr


open PlanarResponse.Opening
open Rel.Transfer (Sensors)
variable {amp Λ δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {par : Parameters} {angle : Fin 6 → ℝ → ℝ}
    {T₀ P₀ R₀ N Q τ β c : ℝ} {p₀ : 0 ≤ T₀}
    {meas : ∀ i, Measurable (angle i)}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {S M P F : ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A+T₀*N} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun w.v w.H X Y e T₀ p₀ par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
      (Λ n) (k n) meas (δ n) (amp n)}


theorem uniform_energy (ex : Expanding r ε α S M P) (pr : 0 < R) :
    ∃ J : ℝ, ∀ n t c,
      energy (E (k n) (r n).pos.le (prefixHistory (r n).le (r n).u))
        (B (k n) (r n).pos.le (r n).D (prefixHistory (r n).le (r n).u)) t c R ≤ J := by
  obtain ⟨C,d⟩ := ex.bounds
  refine ⟨LaunchCap.observedBudget C T₀ (par.A+T₀*N) L e (R+2),?_⟩
  intro n t c
  have v : ∀ s ∈ Icc 0 (r n).time, par.A+s*N ≤ par.A+T₀*N :=
    fun s hs => add_le_add_right
      (mul_le_mul_of_nonneg_right (hs.2.trans (r n).le) (r n).source.safe.growth) _
  exact (d.observed (r n).nominal (ex.unit n) (ex.thin n) (r n).background (r n).pulse.evolution
    d₀ v (r n).support c (R+2) (by positivity) t).trans (budget_mono d.pos d₀ (r n).pos.le (r n).le _ _ _)

/-- A box-to-box comparison, uniform over offsets,
centers, widths and all sufficiently late
members of the approximating sequence. The factor 2 comes from a smooth
outer kernel supported in the wider box. -/
theorem thin_cut (ex : Expanding r ε α S M P) (short : T ∈ Ioo 0 S)
    (ten : T ≤ 10) (pr : 0 < R) {η : ℝ} (pη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ (c : Space) (z h b : ℝ),
      0 < b → b ≤ h → h ≤ 1 →
      (2*b)⁻¹ * across T e L (patch R z b) c (r n).f ≤
        2*|e| * ((2*h)⁻¹ * amount T L (patch (R+1) z h) c (r n).f) + C * √h + η := by
  let Z := par.A+T₀*N
  let G := glancingCost R L Z e T
  let a := η/(|G|+1)
  have pa : 0 < a := by unfold a; positivity
  have small : G*a ≤ η := by
    refine (mul_le_mul_of_nonneg_right ((le_abs_self G).trans (lt_add_one _).le) pa.le).trans_eq ?_
    unfold a
    field_simp
  obtain ⟨A,gate⟩ := gate_bound pa e (SheetRun.cube_rates ex.power ex.law L).2.2
  obtain ⟨K,pk,cap⟩ := cap_bound pr
  obtain ⟨J,field⟩ := uniform_energy ex pr
  let C := rateCost R L Z e (par.loss+Rel.Transfer.Sensors.shift par) N T A K J
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [ex.reach T short.2] with n hn c z h b pb bh h₁
  have v : ∀ s ∈ Icc 0 T, par.A+s*N ≤ Z :=
    fun s hs => add_le_add_right
      (mul_le_mul_of_nonneg_right (hs.2.trans (hn.trans (r n).le)) (r n).source.safe.growth) _
  have o : ∀ s ∈ Icc 0 T, Supported L ((r n).f s) :=
    fun s hs => (r n).support s (Icc_subset_Icc_right hn hs)
  exact (pulse_comparison (r n).pulse pr pb bh h₁ ⟨short.1.le,hn⟩ ten d₀ v ex.momentum.le o
    pa (ex.small n) gate pk cap z c (fun t _ => field n t c)).trans
      (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg _))) small)

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
