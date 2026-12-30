/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureSharp
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMoment

/-! # Every Lipschitz meter and all six number densities at once -/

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


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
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

variable {E : Type*} [NormedAddCommGroup E]
  {f g : Space → E} {t : ℝ}


theorem Compared.lip (h : Compared U x y Λ B) (l : 0 < Λ) (ht : t ∈ Icc 0 10)
    (u : StronglyMeasurable (U t)) {Φ : Cell → E} {K : ℝ≥0}
    (f : LipschitzWith K Φ) (z : Φ 0 = 0) :
    ReadGap (fun a => Φ (U t a)) (fun a => Φ (sharpCells x y Λ t a)) (K*B) :=
  h.read ht K.coe_nonneg (f.continuous.comp_stronglyMeasurable u).aestronglyMeasurable
    (Sharp.integrable x y Φ t l z) (ae_of_all _ fun _ => f.norm_sub_le _ _)

theorem slot_lip {w : Space → ℝ} (m : Measurable w) {K : ℝ≥0}
    (b : ∀ z, |w z| ≤ K) (i : Fin 6) :
    LipschitzWith K (fun u : Cell => ∫ z, u (i,z)*w z) := by
  apply LipschitzWith.of_dist_le_mul
  intro s r
  rw [Real.dist_eq,dist_eq_norm]
  exact Stability.slot_error m b s r i

theorem slot_zero (w : Space → ℝ) (i : Fin 6) : (∫ z, (0:Cell) (i,z)*w z) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with z j
  rw [j,Pi.zero_apply,zero_mul]
  rfl

theorem Compared.slots (h : Compared U x y Λ B) (l : 0 < Λ) (ht : t ∈ Icc 0 10)
    (u : StronglyMeasurable (U t)) {w : Space → ℝ} (m : Measurable w) {K : ℝ≥0}
    (b : ∀ z, |w z| ≤ K) (i : Fin 6) :
    ReadGap (fun a => ∫ z, (U t a) (i,z)*w z)
      (fun a => ∫ z, sharpCells x y Λ t a (i,z)*w z) (K*B) :=
  h.lip l ht u (slot_lip m b i) (slot_zero _ _)

theorem Compared.stocks (h : Compared U x y Λ B) (l : 0 < Λ) (ht : t ∈ Icc 0 10)
    (u : StronglyMeasurable (U t)) (i : Fin 6) :
    ReadGap (fun z => rawCount (U t z) i) (fun z => rawCount (sharpCells x y Λ t z) i) B := by
  simpa only [rawCount,mul_one,NNReal.coe_one,one_mul] using
    h.slots l ht u (measurable_const (a:=(1:ℝ))) (K:=1) (fun _ => by simp) i

theorem raw_zero (i : Fin 6) : rawCount 0 i = 0 := by
  simpa only [rawCount,mul_one] using slot_zero (fun _ => (1:ℝ)) i

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
