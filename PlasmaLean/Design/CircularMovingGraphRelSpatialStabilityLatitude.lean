/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRefinement

/-! # Quantitative room to refine a survey without disturbing the profiles -/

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

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

variable {q' : Survey v W B d D Λ} {z : ℝ}


/-- An entire factor of four is reserved in the mean error. At
most two copies of the local estimate are needed on a refined band. -/
structure Latitude (q : Survey v W B d D Λ) (x : Rel.Kernel.Zone a c 1)
    (y : Rel.Kernel.Zone a c 0.9) (u : ℝ → Space → Cell) (F δ : ℝ) : Prop where
  large : 1 ≤ SI.light*Λ
  allow : Allowance F (4*δ)
  fit : Fits v (resolutionCut Λ)
  width : resolutionCut Λ ≤ q.tested.cuts.geometry.θ
  core : ∀ q' : Survey v W B d D Λ, ∀ z ∈ Icc (0:ℝ) (q'.tested.cuts.geometry.θ/2),
    q'.band z ⊆ scaledInner v (SI.light*Λ)
  edge : ∀ q' : Survey v W B d D Λ, q'.band 1 ⊆ q'.E \ scaledInner v (SI.light*Λ)
  int : ∀ t ∈ Retain.I, IntegrableOn (gap v Λ x y u t) q.E
  level : ∀ z ∈ Ioc (0:ℝ) 1, resolutionCut Λ ≤ z → ∀ t ∈ Retain.I,
    (∫ w in q.Z z, gap v Λ x y u t w) ≤ 3*δ*volume.real (q.Z z)
  band : ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Retain.I,
    (∫ w in q.band z, gap v Λ x y u t w) ≤ 3*δ*volume.real (q.band z)

theorem Latitude.pos (a : Latitude q x y u F δ) : 0 < δ := by linarith only [a.allow.pos]

private theorem overlap {f : Space → ℝ} {S T Z : Set Space}
    (p : ∀ z, 0 ≤ f z) (m : MeasurableSet S) (i : IntegrableOn f S) (j : IntegrableOn f T)
    (s : Z ⊆ S ∪ T) :
    (∫ z in Z, f z) ≤ (∫ z in S, f z) + ∫ z in T, f z := by
  refine (setIntegral_mono_set (i.union j) (ae_of_all _ p)
    (Eventually.of_forall (fun _ h => s h))).trans ?_
  rw [← sub_le_iff_le_add',← setIntegral_sdiff m (i.union j) subset_union_left]
  exact setIntegral_mono_set j (ae_of_all _ p) (Eventually.of_forall fun _ h => h.1.resolve_left h.2)

theorem Latitude.refined (a : Latitude q x y u F δ) (r : Refines q q') :
    Verified q' x y u F := by
  have p := a.pos
  have m := resolution_mem a.large
  refine ⟨⟨a.large,a.core q',a.edge q',?_⟩,?_⟩
  · intro z hz t ht
    obtain ⟨f,s,_,_⟩ := q.band_data a.large hz
    obtain ⟨_,s',j,k⟩ := q'.band_data a.large hz
    rw [r.vessel] at s'
    have b := a.int t ht
    have w := overlap gap_nonneg f (b.mono_set s)
      (b.mono_set (q.tested.cuts.sub_E (Ioc_subset_Icc_self m))) (r.band_sub a.large hz)
    have l := a.level _ m le_rfl _ ht
    have c : volume.real (q.Z (resolutionCut Λ)) ≤ volume.real (q.band z) := by
      rw [q.tested.cuts.size _ (Ioc_subset_Icc_self m)]
      exact annulus_volume q.tested.cuts a.large hz
    refine ⟨j,k,b.mono_set s',?_⟩
    have y : (∫ w in q'.band z, gap v Λ x y u t w) ≤ 3*(4*δ)*volume.real (q'.band z) := by
      rw [r.band_vol a.large hz]
      linarith only [w,l,a.band z hz t ht,mul_le_mul_of_nonneg_left c p.le,
        mul_nonneg p.le (show 0 ≤ volume.real (q.band z) from measureReal_nonneg)]
    linarith only [mul_le_mul_of_nonneg_left y (bandCost_pos F).le,
      mul_le_mul_of_nonneg_right a.allow.profile k.le]
  intro z hz l
  apply a.allow.approved hz
  intro t ht
  rw [r.above z l]
  exact (a.level z hz l t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [p]) measureReal_nonneg)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
