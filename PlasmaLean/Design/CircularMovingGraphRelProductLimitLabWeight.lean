/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSource

/-! # Compact time-space tests in laboratory momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {φ : Weight} {S : ℝ}

/-- Read a physical kinetic test in translated coordinates on the
approximating plasma. The momentum coordinates and time are unchanged. -/
def offsetTest (a : Space) (φ : Weight) : Weight :=
  fun i y => φ i (y.1,y.2.1 - a,y.2.2)

/-- The test in the momentum-fiber language of the limiting law. -/
def cellTest (φ : Weight) (x : Spacetime) (y : Species.Momentum) : ℝ :=
  φ y.1 (x.fst,x.snd,y.2)

/-- The projected observation window inside the limiting open interval. -/
def region (S : ℝ) (φ : Weight) : Set Spacetime :=
  Mild.Pulse.slab S ∩ ⋃ i, Mild.Pulse.spacetime '' tsupport (φ i)

/-- The usual compact kinetic tests remain compact after translation. -/
theorem offset_test (a : Space) (h : Test φ) : Test (offsetTest a φ) := by
  constructor
  · intro i
    exact (h.cont i).comp (show Continuous
      (fun v : ℝ × Point => (v.1,v.2.1-a,v.2.2)) by fun_prop)
  intro i
  have e : offsetTest a φ i = φ i ∘ (Homeomorph.subRight (0,a,(0:Space))) := by
    ext v
    change φ i (v.1,v.2.1-a,v.2.2) = φ i (v.1-0,v.2.1-a,v.2.2-0)
    simp
  rw [e]
  exact (h.supp i).comp_homeomorph _

/-- Translation also preserves the differentiability needed in the weak
kinetic equation. -/
theorem offset_smooth (a : Space) (h : ∀ i, ContDiff ℝ 1 (φ i)) (i : Fin 6) :
    ContDiff ℝ 1 (offsetTest a φ i) :=
  (h i).comp (show ContDiff ℝ 1 (fun v : ℝ × Point => (v.1,v.2.1-a,v.2.2)) by fun_prop)

/-- Every compact kinetic test is eligible for variable momentum testing. -/
theorem laboratory (h : Test φ) (σ : Measure Spacetime) : LabTest σ (cellTest φ) := by
  have d (x : Spacetime) (i : Fin 6) :
      Continuous (fun p => cellTest φ x (i,p)) :=
    (h.cont i).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  refine ⟨measurable_uncurry_of_continuous_of_measurable ?_
    (fun x => measurable_from_prod_countable_right fun i => (d x i).measurable),d,?_⟩
  · intro y
    exact (h.cont y.1).comp ((WithLp.continuous_fst 2 ℝ Space).prodMk
      ((WithLp.continuous_snd 2 ℝ Space).prodMk continuous_const))
  intro _
  obtain ⟨C,b⟩ := h.bound
  refine ⟨|C|,abs_nonneg _,ae_of_all _ fun x y _ => ?_⟩
  have l := b x.fst (x.snd,y)
  rw [Complex.norm_real] at l
  exact l.trans (le_abs_self _)

/-- The projection of the six compact test supports lies in a region
of finite space-time measure. -/
theorem region_bounds (h : Test φ) (S : ℝ) :
    MeasurableSet (region S φ) ∧ volume (region S φ) < ⊤ ∧
    region S φ ⊆ Mild.Pulse.slab S := by
  have k : IsCompact (⋃ i, Mild.Pulse.spacetime '' tsupport (φ i)) :=
    isCompact_iUnion fun i => (h.supp i).isCompact.image Mild.Pulse.spacetime.continuous
  have m : MeasurableSet (Mild.Pulse.slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  exact ⟨m.inter k.measurableSet,(measure_mono inter_subset_right).trans_lt
    k.measure_lt_top,inter_subset_left⟩

/-- The test vanishes away from its space-time projection at interior
times. No vanishing at time zero is needed here. -/
theorem region_off {t : ℝ} {x : Space} (i : t ∈ Ioo 0 S)
    (a : WithLp.toLp 2 (t,x) ∉ region S φ) (y : Species.Momentum) :
    cellTest φ (WithLp.toLp 2 (t,x)) y = 0 := by
  by_contra e
  exact a ⟨i,mem_iUnion.mpr ⟨y.1,(t,x,y.2),subset_tsupport _ e,rfl⟩⟩

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
