/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbParticles

/-! # A perturbed phase launch for the existing Maxwell initial data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open PlanarCap

variable {D I O : Set Space} {δ Λ M P R e : ℝ} {α : Kernel.Preparation} {κ : ℝ}
    {X : Kernel.Zone α κ 1} {Y : Kernel.Zone α κ 0.9}
    {w : Total} (a : Profile D δ)

theorem Profile.control (d : δ ≤ 1) {p : ENNReal} (v : MemLp (⇑w) p ν) :
    MemLp (a.apply w) p ν := by
  have m : AEStronglyMeasurable (a.apply w) ν :=
    (measurable_const.add a.meas).aestronglyMeasurable.mul v.aestronglyMeasurable
  apply (v.norm.const_mul (2:ℝ)).mono' m
  filter_upwards with z
  rw [apply,norm_mul,Real.norm_of_nonneg (a.range d z).1]
  exact mul_le_mul_of_nonneg_right (a.range d z).2 (norm_nonneg _)

def Profile.modulate (d : δ ≤ 1) (w : Total) : Total :=
  (a.control d (Lp.memLp w)).toLp _

theorem Profile.modulate_ae (d : δ ≤ 1) (w : Total) :
    ⇑(a.modulate d w) =ᵐ[ν] a.apply w := (a.control d (Lp.memLp w)).coeFn_toLp

theorem Profile.near (d : δ ≤ 1) (w : Total) : Near D δ w (a.modulate d w) := by
  filter_upwards [a.modulate_ae d w] with z k
  rw [k]
  exact ⟨a.relative _ _,a.fix _ z⟩

/-- The actual (non-Lp) representative at the device scale. -/
def datum (X : Kernel.Zone α κ 1) (Y : Kernel.Zone α κ 0.9)
    (I O : Set Space) (Λ : ℝ) : Phase → ℝ :=
  particles X Y 1 (Dilation.back Λ ⁻¹' I) (Dilation.back Λ ⁻¹' O)

theorem datum_ae (h : Agrees X Y I O 1 Λ w) :
    ⇑w =ᵐ[ν] datum X Y I O Λ := by
  filter_upwards [h] with z hz
  rw [datum,particles]
  split
  · exact hz.1 ‹_›
  split
  · exact hz.2.1 ⟨‹_›,‹_›⟩
  exact hz.2.2 ‹_›

theorem Profile.rep (d : δ ≤ 1) (h : Agrees X Y I O 1 Λ w) :
    ⇑(a.modulate d w) =ᵐ[ν] a.apply (datum X Y I O Λ) := by
  filter_upwards [a.modulate_ae d w,datum_ae h] with z h e
  rw [h,apply,apply,e]

theorem Profile.start (d : δ ≤ 1) (s : Start (charges e) M P R w)
    (h : Agrees X Y I O 1 Λ w) :
    Start (charges e) (2*M) P R (a.modulate d w) := by
  have eq := a.modulate_ae d w
  have empty := (a.near d w).vacant
  refine ⟨?_,(a.control d s.two).ae_eq eq.symm,?_,?_,?_⟩
  · filter_upwards [eq,s.box] with z k m
    rw [k,apply]
    exact ⟨mul_nonneg (a.range d z).1 m.1,
      mul_le_mul (a.range d z).2 m.2 m.1 (by norm_num)⟩
  · filter_upwards [empty,s.spatial] with z j k x
    exact j (k x)
  · filter_upwards [empty,s.momentum] with z j k x
    exact j (k x)
  filter_upwards [Measure.ae_ae_of_ae_prod (a.rep d h)] with x k
  unfold Species.density
  rw [integral_congr_ae (k.mono fun y j => congrArg (fun t => t*charges e y.1) j)]
  exact a.neutral X Y _ _ x e

/-- Any such odd modulation yields realizable neutral launch data on the
same device. The size and momentum supports are unchanged. The doubled
phase ceiling may be selected before choosing the perturbation. -/
theorem Profile.launch (d : δ ≤ 1) (s : Start (charges e) M P R w)
    (h : Agrees X Y I O 1 Λ w) :
    ∃ w' : Total, Start (charges e) (2*M) P R w' ∧ Near D δ w w' ∧
      ⇑w' =ᵐ[ν] a.apply (datum X Y I O Λ) ∧
      Moments (datum X Y I O Λ) (a.apply (datum X Y I O Λ)) :=
  ⟨a.modulate d w,a.start d s h,a.near d w,a.rep d h,a.moments _ _ _ _⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
