/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSpecies

/-! # Essential phase bounds on almost every complete kinetic slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


open Pulse.Every

theorem slice_ae {w : Phase → Prop} (m : MeasurableSet {z | w z}) :
    (∀ᵐ z ∂slabMeasure (ball b d) L, w z) ↔
    ∀ᵐ x ∂volume.restrict (ball b d), ∀ i : Fin 6,
      ∀ᵐ p ∂Average.ν L, w (x,i,p) := by
  rw [expanded,Measure.ae_prod_iff_ae_ae m]
  have j (x : Space) : (∀ᵐ y ∂Measure.count.prod (Average.ν L), w (x,y)) ↔
      ∀ i : Fin 6, ∀ᵐ p ∂Average.ν L, w (x,i,p) := by
    have u : MeasurableSet {y | w (x,y)} :=
      m.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.ae_prod_iff_ae_ae u,Measure.ae_count_iff]
  exact eventually_congr (Eventually.of_forall j)

def SlabClose (b : Space) (d L C : ℝ) (Y : Pulse.Exterior.Profile) (t : ℝ) (f : Phase → ℝ) :=
  ∀ᵐ z ∂slabMeasure (ball b d) L, |f z-homogeneous Y t z| ≤ C

theorem slab_meas {f : Phase → ℝ} (mf : Measurable f)
    (ref : ReferenceCell a s P 10 L Y V') (t C : ℝ) :
    MeasurableSet {z | |f z-homogeneous Y t z| ≤ C} := by
  obtain ⟨_,u⟩ := homogeneous_reg ref
  simp only [← Real.norm_eq_abs]
  exact measurableSet_le (mf.sub (u t).1).norm measurable_const

theorem Sampled.slices (z : Sampled r V' b d C)
    (ref : ReferenceCell a s P 10 L Y V') (p : 0 ≤ P.A+10*N) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∃ f,
      Every.Slice (envelope P (P.A+10*N) (Λ*R+10) L) (rhs r) t f ∧
      SlabClose b d L C Y t f := by
  filter_upwards [ae_all_iff.mpr (z.species ref),
    ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
      (good r.whole p)] with t g hs
  obtain ⟨f,j,e⟩ := hs
  refine ⟨f,j,(slice_ae (slab_meas j.meas ref _ _)).mpr ?_⟩
  filter_upwards [ae_restrict_of_ae e,ae_all_iff.mpr g] with x hx h i
  filter_upwards [ae_restrict_of_ae (species_ae hx i),Stability.slot r (WithLp.toLp 2 (t,x)) i,h i]
    with p hp hq hc
  rw [← hp]
  change |cellsOf L r.g (WithLp.toLp 2 (t,x)) (i,p) - _| ≤ _
  rw [hq]
  exact hc

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
