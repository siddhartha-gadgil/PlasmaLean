/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureNominal

/-! # A single minimum reference stock for both performance inequalities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


/-- Dimensionless multiple of the absolute cell error. All cuts with
larger reference electron stock pass the same performance tests. -/
def price (b : Family J x e M 10) (y : Zone v.a c 0.9) (hi : Rel.Collision.A+7000 ≤ F) :=
  max 1 (max ((16.398*50 + 17589*10*eventPrice b hi)/gainSlack x y)
    ((0.00004+3500*eventPrice b hi+depositPrice b hi)/0.01106))

theorem price_pos (b : Family J x e M 10) (y : Zone v.a c 0.9) (hi : Rel.Collision.A+7000 ≤ F) :
    0 < price b y hi := zero_lt_one.trans_le (le_max_left ..)

theorem headroom (p : 0 ≤ B) {R : ℝ} (q : price b₀ y hi * B < R) :
    B < R ∧ (16.398*50+17589*10*eventPrice b₀ hi)*B < gainSlack x y * R ∧
    (0.00004+3500*eventPrice b₀ hi+depositPrice b₀ hi)*B < 0.01106 * R := by
  have u {A : ℝ} (a : A ≤ price b₀ y hi) := (mul_le_mul_of_nonneg_right a p).trans_lt q
  refine ⟨by simpa only [one_mul] using u (le_max_left ..),?_,?_⟩
  · rw [mul_comm (gainSlack x y),← div_lt_iff₀ (gainSlack_pos x y),mul_comm _ B,
      mul_div_assoc,mul_comm B]
    exact u (le_max_of_le_right (le_max_left ..))
  rw [mul_comm (0.01106:ℝ),← div_lt_iff₀ (by norm_num : (0:ℝ) < 0.01106),mul_comm _ B,
    mul_div_assoc,mul_comm B]
  exact u (le_max_of_le_right (le_max_right ..))

theorem Compared.nonneg (h : Compared U x y Λ B) : 0 ≤ B :=
  (integral_nonneg fun _ => norm_nonneg _).trans (h 0 (by norm_num)).2

/-- The raw launch denominator in a cut uses its own electron number.
No containment relation with either pressure region is assumed. -/
structure Productive (b : Calibrated) (P : Parameters) (U : ℝ → Space → Cell)
    (D : Set Space) : Prop where
  stock : 0 < measuredStock U D
  gain : 16.398 < 17589*Stability.burn b P U D 10 / (50*measuredStock U D)
  reserve : ∀ t ∈ Icc 0 10, 0.00004*measuredStock U D*t ≤
    3500*Stability.burn b P U D t - alphaEnergy b U D t

include g in
theorem Radials.productive (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) {D : Set Space} (q : price b₀ y hi*B < referenceStock v Λ D) :
    Productive v.a.p b₀.P U D := by
  obtain ⟨p,a,b⟩ := headroom h.nonneg q
  have c := abs_le.mp (h.measuredStock d.length (readable d.profile d.evolution tr 0) D)
  have i : 0 < measuredStock U D := by linarith only [p,c.1]
  refine ⟨i,(lt_div_iff₀ (mul_pos (by norm_num) i)).mpr ?_,?_⟩
  · have m := g.burn d tr h (by norm_num : (10:ℝ) ∈ Icc 0 10) D
    linarith only [a,(abs_le.mp m).1,c.2,reference_gain x y Λ D]
  intro t ht
  have j := abs_le.mp (g.burn d tr h ht D)
  have k := abs_le.mp (g.alpha_energy d tr h ht D)
  linarith only [mul_le_mul_of_nonneg_right b.le ht.1,j.1,k.2,
    mul_le_mul_of_nonneg_right c.2 ht.1,reference_reserve x y Λ D ht]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
