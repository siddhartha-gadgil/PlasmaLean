/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRead

/-! # Integrating a two-phase reading exactly before comparison -/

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


namespace Sharp
variable (x y) (F : Cell → E) (t : ℝ)

theorem inner_meas (v : Device τ β) (Λ : ℝ) : MeasurableSet (scaledInner v.v Λ) :=
  v.v.dom.oi.measurableSet.preimage (show Measurable (Dilation.back Λ) by
    unfold Dilation.back; fun_prop)

theorem outer_meas (v : Device τ β) (Λ : ℝ) : MeasurableSet (scaledOuter v.v Λ) :=
  v.v.dom.oo.measurableSet.preimage (show Measurable (Dilation.back Λ) by
    unfold Dilation.back; fun_prop)

theorem inner_finite (v : Device τ β) (l : 0 < Λ) : volume (scaledInner v.v Λ) ≠ ⊤ :=
  (measure_lt_top_mono subset_closure (Dilation.scale_compact l v.v.dom.ci).measure_lt_top).ne

theorem outer_finite (v : Device τ β) (l : 0 < Λ) : volume (scaledOuter v.v Λ) ≠ ⊤ :=
  (measure_lt_top_mono subset_closure (Dilation.scale_compact l v.v.dom.co).measure_lt_top).ne

theorem shell_finite (v : Device τ β) (l : 0 < Λ) :
    volume (scaledOuter v.v Λ \ scaledInner v.v Λ) ≠ ⊤ :=
  ne_top_of_le_ne_top (outer_finite v l) (measure_mono sdiff_subset)

theorem schedule (Λ : ℝ) (h : F 0 = 0) :
    (fun z => F (sharpCells x y Λ t z)) =
      (scaledInner v.v Λ).indicator (fun _ => F ((inventory x).cell t)) +
      (scaledOuter v.v Λ \ scaledInner v.v Λ).indicator (fun _ => F ((inventory y).cell t)) := by
  funext z
  change F (if z ∈ scaledInner v.v Λ then _ else if z ∈ scaledOuter v.v Λ then _ else _) = _
  by_cases i : z ∈ scaledInner v.v Λ <;> by_cases o : z ∈ scaledOuter v.v Λ <;> simp [i,o,h]

theorem pieces (l : 0 < Λ) :
    Integrable ((scaledInner v.v Λ).indicator (fun _ => F ((inventory x).cell t))) ∧
    Integrable ((scaledOuter v.v Λ \ scaledInner v.v Λ).indicator
      (fun _ => F ((inventory y).cell t))) :=
  ⟨(integrable_indicator_iff (inner_meas v Λ)).mpr (integrableOn_const (inner_finite v l)),
    (integrable_indicator_iff ((outer_meas v Λ).diff (inner_meas v Λ))).mpr
      (integrableOn_const (shell_finite v l))⟩

theorem integrable (l : 0 < Λ) (h : F 0 = 0) :
    Integrable (fun z => F (sharpCells x y Λ t z)) := by
  rw [schedule x y F t Λ h]
  exact (pieces x y F t l).1.add (pieces x y F t l).2

variable [NormedSpace ℝ E] [CompleteSpace E]

theorem cut (l : 0 < Λ) (h : F 0 = 0) (D : Set Space) :
    (∫ z in D, F (sharpCells x y Λ t z)) =
      volume.real (D ∩ scaledInner v.v Λ) • F ((inventory x).cell t) +
      volume.real (D ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) • F ((inventory y).cell t) := by
  rw [schedule x y F t Λ h]
  obtain ⟨i,j⟩ := pieces x y F t l
  rw [integral_add' i.integrableOn j.integrableOn,setIntegral_indicator (inner_meas v Λ),
    setIntegral_indicator ((outer_meas v Λ).diff (inner_meas v Λ)),setIntegral_const,
    setIntegral_const]

theorem whole (l : 0 < Λ) (h : F 0 = 0) :
    (∫ z, F (sharpCells x y Λ t z)) =
      (Λ^3 * volume.real (Mollifier.inside v)) • F ((inventory x).cell t) +
      (Λ^3 * volume.real (outsideRegion v \ Mollifier.inside v)) • F ((inventory y).cell t) := by
  have p := cut x y F t l h univ
  rw [setIntegral_univ,univ_inter,univ_inter] at p
  rw [p,← Dilation.volume_scale l v.v.dom.oi.measurableSet,
    ← Dilation.volume_scale l (v.v.dom.oo.measurableSet.diff v.v.dom.oi.measurableSet)]
  rfl

end Sharp

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
