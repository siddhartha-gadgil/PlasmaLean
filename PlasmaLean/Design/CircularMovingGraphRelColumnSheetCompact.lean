/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetApproximation
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompareLimit

/-! # Compactly supported smooth comparison tests in three-dimensional coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

open Wedge.Remove WeakSpin Translate AngleTest

theorem plateau {K : Set Domain} (k : IsCompact K) :
    ∃ ζ : Domain → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      ∀ z ∈ K, ζ =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨L,l,h,_⟩ := exists_compact_between k isOpen_univ (subset_univ _)
  obtain ⟨M,m,g,_⟩ := exists_compact_between l isOpen_univ (subset_univ _)
  obtain ⟨ζ,d,_,s,w⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    isOpen_interior l.isClosed g
  refine ⟨ζ,d,m.of_isClosed_subset (isClosed_tsupport _) ?_,fun z hz => ?_⟩
  · rw [tsupport,s]
    exact closure_minimal interior_subset m.isClosed
  filter_upwards [mem_interior_iff_mem_nhds.mp (h hz)] with x e
  exact (w x).mp e

theorem lap_local {f g : Domain → ℝ} {z : Domain} (e : f =ᶠ[𝓝 z] g) :
    AngleTest.lap (sliceP f z) z.2.2 = AngleTest.lap (sliceP g z) z.2.2 := by
  apply Finset.sum_congr rfl
  intro j _
  have m : Continuous (fun t => AngleTest.orbit j z.2.2 t) :=
    (orbit_smooth j).continuous.comp (continuous_const.prodMk continuous_id)
  have v : Continuous (fun t => (z.1,z.2.1,AngleTest.orbit j z.2.2 t)) :=
    continuous_const.prodMk (continuous_const.prodMk m)
  have u := v.tendsto 0
  simp only [orbit_zero,Prod.mk.eta] at u
  exact (e.comp_tendsto u).deriv.deriv_eq

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {K : Set Point} {rate : Fin 6 → ℝ}
    {b : ScalePath} {ks : ℕ → ℝ}

structure CompactLaw (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (K : Set Point)
    (rate : Fin 6 → ℝ) (b : ScalePath) (X : ℕ → Pulse.Weight) : Prop where
  regular : ∀ n i, ContDiff ℝ ∞ (X n i)
  support : ∃ D : Set Domain, IsCompact D ∧ ∀ n i, tsupport (X n i) ⊆ D
  initial : ∀ i, SmallL1 (volume.restrict K) (fun n y =>
    X n i (0,y) - seedProfile l r₀ Z i (c.reduced y))
  density : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K)
    (fun n z => X n i z - c.population r i z)
  residual : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K)
    (fun n z => c.kinetic r i (rate i) (X n i) z - c.emission Q i z)
  gradient : ∀ i, ∀ A ≤ T, SmallL1 (localZone A K) (fun n z =>
    ‖grad (X n i) z - fderiv ℝ (sliceP (c.spatial r b n i) z) z.2.2‖)

theorem localize (k : IsCompact K) (a : c.Approximation r Q K rate b ks) :
    ∃ X, c.CompactLaw r Q K rate b X := by
  obtain ⟨ζ,d,j,u⟩ := plateau ((isCompact_Icc (a:=0) (b:=T)).prod k)
  let f := c.comparisonProfile r b ks
  let X : ℕ → Pulse.Weight := fun n i z => ζ z * f n i z
  have m (n i) (z : Domain) (h : z ∈ Icc 0 T ×ˢ K) :
      X n i =ᶠ[𝓝 z] f n i := by
    filter_upwards [u z h] with y hy
    simp [X,hy]
  have w (n i) (A : ℝ) (l : A ≤ T) :
      ∀ᵐ z ∂localZone A K, X n i =ᶠ[𝓝 z] f n i := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)] with z h e
    exact m _ _ z ⟨⟨h.1.le,h.2.trans l⟩,e⟩
  refine ⟨X,fun n i => d.mul (a.smooth n i),⟨_,j.isCompact,fun n i => ?_⟩,?_,?_,?_,?_⟩
  · apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport ζ (show ζ z ≠ 0 from fun e => hz (by simp [X,e]))
  · intro i
    apply (a.initial i).congr
    intro n
    filter_upwards [ae_restrict_mem k.measurableSet] with y hy
    rw [(m n i (0,y) ⟨⟨le_rfl,r.pt.le⟩,hy⟩).eq_of_nhds]
  · intro i A l
    apply (a.density i A l).congr
    intro n
    filter_upwards [w n i A l] with z hz
    rw [hz.eq_of_nhds]
  · intro i A l
    apply (a.residual i A l).congr
    intro n
    filter_upwards [w n i A l] with z hz
    rw [kinetic,kinetic,hz.fderiv_eq,lap_local hz]
  intro i A l
  apply (a.gradient i A l).congr
  intro n
  filter_upwards [w n i A l] with z hz
  rw [grad,grad,hz.fderiv_eq]

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
