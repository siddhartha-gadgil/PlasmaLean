/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUniformStretch
public import PlasmaLean.Design.CircularWallStrongSlope
public import PlasmaLean.Design.CircularWallInverseDiscrepancy

/-! # Quadratic vacuum limit for jointly smooth paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

structure SmoothPath (Φ : ℝ → Space ≃ₜ Space) : Prop where
  start : ∀ x, Φ 0 x = x
  forward : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2)
  backward : ContDiff ℝ 2 (fun p : ℝ × Space => (Φ p.1).symm p.2)

variable {Φ : ℝ → Space ≃ₜ Space} {D U : Set Space}

theorem uniform_on_shell (cp : IsCompact D)
    {V : Set (ℝ × Space)} (op : IsOpen V) (sub : ∀ x ∈ D, (0,x) ∈ V) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ x ∈ D, (s,x) ∈ V := by
  obtain ⟨u,v,ou,_,su,sv,inc⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) cp op (by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      exact (show s = 0 from hs).symm ▸ sub x hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (su (mem_singleton 0)))] with s hs
  exact fun _ hx => inc ⟨hs,sv hx⟩

def referenceRate (Φ : ℝ → Space ≃ₜ Space) (Y : Space → Space) (x : Space) :=
  deriv (fun t => (Y - pushField (Φ t).symm Y) x) 0

theorem SmoothPath.limit (h : SmoothPath Φ) (cp : IsCompact D)
    {Y : Space → Space} (vac : VacuumField U Y) (sub : D ⊆ U)
    (v : ∀ s : ℝ, ShellL2 (Φ s '' D))
    (m : ∀ᶠ s in 𝓝[≠] (0:ℝ), LeastShell (Φ s '' D) (pushField (Φ s) Y) (v s)) :
    ∃ b₀ v₀ : ShellL2 D, ⇑b₀ =ᵐ[volume.restrict D] referenceRate Φ Y ∧
      ShellProjection D b₀ v₀ ∧ Tendsto (fun s => (∫ y in Φ s '' D, ‖v s y - Y y‖^2) / s^2)
        (𝓝[≠] 0) (𝓝 (‖v₀‖^2)) := by
  obtain ⟨reg,zero⟩ := inverse_discrepancy vac sub Φ h.start h.forward h.backward
  obtain ⟨b,b₀,lim,val,eq⟩ := strong_slope cp (fun s => Y - pushField (Φ s).symm Y) reg zero
  obtain ⟨K,lk,bd⟩ := uniform_stretch cp Φ h.start h.forward h.backward
  obtain ⟨v₀,p⟩ := projection_exists cp b₀
  refine ⟨b₀,v₀,val,p,minimum_bulk_limit cp vac sub Φ K v b b₀ v₀ p lim lk ?_⟩
  have inc := uniform_on_shell cp (vac.isOpen.preimage h.forward.continuous)
    (fun x hx => by simpa [h.start] using sub hx)
  filter_upwards [eq,bd,inc,m] with s he hb hi hm
  refine ⟨h.forward.comp (contDiff_const.prodMk contDiff_id),
    h.backward.comp (contDiff_const.prodMk contDiff_id),hb.1,hb.2,?_,hm,he⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hi x hx

end Persist

end PlasmaLean.Circular.Construction.Flow
