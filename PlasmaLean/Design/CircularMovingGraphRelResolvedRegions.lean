/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedShield

/-! # Exact homogeneous cells throughout a full physical pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open PlanarCap CompleteRun Rel.Kernel.Local.Reaction

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem vacuum :
    ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L 0 0 := by
  obtain ⟨run⟩ := b.source F hi
  refine ⟨fun _ => contDiff_const,fun _ => ?_,fun _ _ _ _ _ => rfl,
    fun _ _ => Lp.coeFn_zero ℝ 1 Species.μ, ?_, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · intro t _
    simp only [Pi.zero_apply,run.zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [j]; simp [dt]
  · exact fun _ _ => box_square (M:=0) ((Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ a => ⟨a.ge,a.le⟩)
  · exact fun _ _ => (Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ e _ => e


theorem regions (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (q : a ∉ cthickening 13 (modified v W w Λ))
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ p ∂volume.restrict (ball a 1),
      Operation.LocalPiece z x y (scaledInner v.v Λ) (scaledOuter v.v Λ) t p := by
  obtain ⟨M,R,pair,l,m⟩ := cover
  have s₀ := b.settings l m d.room.le d.gate hi
  have i₀ : a ∉ cthickening 13 (frontier (scaledInner v.v Λ)) :=
    fun r => q (cthickening_subset_of_subset _
      (subset_union_left.trans (modified_faces (w:=w) d.length W)) r)
  have i₁ : a ∉ cthickening 13 (frontier (scaledOuter v.v Λ)) :=
    fun r => q (cthickening_subset_of_subset _
      (subset_union_right.trans (modified_faces (w:=w) d.length W)) r)
  have j := field_quiet u d.width d.length (x:=a) (R:=13)
    (fun r h => (away_modified q r (ball_subset_closedBall h)).2)
  have start {Y : Pulse.Exterior.Profile}
      (a₀ : ∀ p : Species.Phase, p.1 ∈ ball a 12 →
        particles x y 1 (scaledInner v.v Λ) (scaledOuter v.v Λ) p = value Y 0 p.2) :
      ∀ᵐ p ∂ν, p.1 ∈ ball a 12 → d.profile.data.total p = value Y 0 p.2 :=
    (d.match_off y q).mono fun p e h => (e h).trans (a₀ p h)
  have k : ball a 1 ⊆ ball a 12 := ball_subset_ball (by norm_num)
  have sub : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  by_cases i : a ∈ scaledInner v.v Λ
  · have si : ball a 12 ⊆ scaledInner v.v Λ := fun w hw => (same_side i₀ w hw).mpr i
    have l := d.evolution.agreement g b.box sg (s₀.ref pair.inner le_rfl) (inventory x).continuous
      pair.start.le pair.inner.density (start (inner_start _ si)) j t ht
    filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
    exact ⟨fun _ => h,fun _ n => (n (si (k hw))).elim,fun n => (n (sub (si (k hw)))).elim⟩
  have ni : Disjoint (ball a 12) (scaledInner v.v Λ) :=
    disjoint_left.mpr fun w hw r => i ((same_side i₀ w hw).mp r)
  by_cases o : a ∈ scaledOuter v.v Λ
  · have so : ball a 12 ⊆ scaledOuter v.v Λ := fun w hw => (same_side i₁ w hw).mpr o
    have l := d.evolution.agreement g b.box sg (s₀.ref pair.outer le_rfl) (inventory y).continuous
      pair.start.le pair.outer.density (start (middle_start _ ni so)) j t ht
    filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
    exact ⟨fun m => (disjoint_left.mp ni (k hw) m).elim,fun _ _ => h,
      fun n => (n (so (k hw))).elim⟩
  have no : Disjoint (ball a 12) (scaledOuter v.v Λ) :=
    disjoint_left.mpr fun w hw r => o ((same_side i₁ w hw).mp r)
  have r := vacuum (b:=b) (hi:=hi) (L:=L)
  have l := d.evolution.agreement g b.box sg r continuous_const pair.start.le
    (fun _ _ _ => ⟨le_rfl,pair.start.le⟩) (start (vacuum_start ni no)) j t ht
  filter_upwards [l,ae_restrict_mem measurableSet_ball] with w h hw
  exact ⟨fun m => (disjoint_left.mp ni (k hw) m).elim,
    fun m _ => (disjoint_left.mp no (k hw) m).elim,fun _ => h⟩


theorem local_piece (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ p ∂volume, p ∉ cthickening 13 (modified v W w Λ) →
      Operation.LocalPiece z x y (scaledInner v.v Λ) (scaledOuter v.v Λ) t p :=
  patch_cover (D:=(cthickening 13 (modified v W w Λ))ᶜ)
    (fun _ h => d.regions cover g sg h t ht)

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
