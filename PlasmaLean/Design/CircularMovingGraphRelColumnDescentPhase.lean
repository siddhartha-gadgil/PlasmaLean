/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentMean
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumThroughout
public import PlasmaLean.Design.CircularMovingGraphRelProductLimitIdentify
public import PlasmaLean.Design.CircularMovingGraphPlanarTested

/-! # The six-species line profile and the full spatial equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone
open Kernel.Local.Reaction
namespace Column

/-- Transpose spatial and momentum integration while retaining time. -/
theorem swap_pair {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (η : Measure Y) (ξ : Measure Z) [SFinite μ] [SFinite η] [SFinite ξ] :
    MeasurePreserving (fun a : (X × Y) × Z => ((a.1.1,a.2),a.1.2))
      ((μ.prod η).prod ξ) ((μ.prod ξ).prod η) :=
  ((measurePreserving_prodAssoc μ ξ η).symm _).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ η ξ))

/-- Variables treated as passive parameters for the transverse Fubini argument. -/
def slice (g : Spacetime → Space → ℝ) (a : ℝ × Space) (x : Space) :=
  g (WithLp.toLp 2 (a.1,x)) a.2

def linePhase (b : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (i : Fin 6) (z : ℝ × ℝ) (p : Space) :=
  diskMean b (slice (g i)) (z.1,p) z.2

variable {T C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}

theorem slice_meas {G : Spacetime → Space → ℝ} (m : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (slice G)) :=
  m.comp (((WithLp.measurable_toLp 2 _).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))

theorem linePhase_box (h : ∀ i, Pulse.LimitBox C (g i)) :
    Planar.Kinetic.PhaseBox C (linePhase b g) := by
  intro i
  refine ⟨(diskMean_meas (b:=b) (slice_meas (h i).1)).comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)),?_⟩
  intro z p
  have l : 0 ≤ C := ((h i).2 0 0).1.trans ((h i).2 0 0).2
  exact diskMean_box _ _ _ l (ae_of_all _ fun _ => (h i).2 _ _)

theorem linePhase_off (k : ℝ × ℝ) (l : b-2 < |k.2|) (i : Fin 6) (p : Space) :
    linePhase b g i k p = 0 := by
  rw [linePhase,diskMean,ite_eq_right (not_le.mpr l)]

/-- Spatial symmetry on each probe of the momentum ball. Null sets may
depend on the requested tangent translation. -/
def Symmetric (T b L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) :=
  ∀ i, ∀ y : Space, ⟪y,axis⟫ = 0 → ‖y‖ ≤ 1 →
    ∀ᵐ u ∂((volume.restrict (Ioc 0 T)).prod (volume : Measure Space)).prod (Average.ν L),
      u.1.2 ∈ closedBall (0:Space) b →
        g i (WithLp.toLp 2 (u.1.1,u.1.2+y)) u.2 = g i (WithLp.toLp 2 u.1) u.2

theorem Symmetric.flat (h : Symmetric T b L g) (i : Fin 6) :
    FlatDensity ((volume.restrict (Ioc 0 T)).prod (Average.ν L)) b (slice (g i)) := by
  intro y q v
  exact (swap_pair _ _ _).quasiMeasurePreserving.ae (h i y q v)

theorem Symmetric.slots (h : Symmetric T b L g)
    (m : ∀ i, Measurable (Function.uncurry (g i))) :
    ∀ᵐ u ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Space), Cylinder b u.2 →
      ∀ i, linePhase b g i (u.1,u.2 2) =ᵐ[Average.ν L] g i (WithLp.toLp 2 u) := by
  have f (i : Fin 6) : ∀ᵐ u ∂((volume.restrict (Ioc 0 T)).prod
      (volume : Measure Space)).prod (Average.ν L), Cylinder b u.1.2 →
      linePhase b g i (u.1.1,u.1.2 2) u.2 = g i (WithLp.toLp 2 u.1) u.2 :=
    (swap_pair _ _ _).quasiMeasurePreserving.ae ((h.flat i).descend (slice_meas (m i)))
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.mpr f)] with u a c i
  exact a.mono fun _ v => v i c

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
