/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyWindow
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyGradient
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemove

/-! # Annular tests in physical coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Transfer Kernel.Local.Reaction Column.Change Column.Sheet Wedge.Remove
open Average (Spacetime)
open scoped ENNReal ContDiff

variable (c : Coordinates) {A R ρ : ℝ} {K : Set Space} {ψ : ℝ × Space → ℝ} {φ : Weight}

def position : Space ≃ₜ Space :=
  (Homeomorph.subRight c.origin).trans c.O.toHomeomorph

theorem position_eq (x : Space) : position c x = c.O (x-c.origin) := rfl

def frame : Domain ≃ₜ Domain :=
  (Homeomorph.refl ℝ).prodCongr ((position c).prodCongr c.O.toHomeomorph)

theorem frame_eq (z : Domain) :
    frame c z = (z.1,position c z.2.1,c.O z.2.2) := rfl

def linear : Domain →L[ℝ] Domain :=
  let o := c.O.toContinuousLinearEquiv.toContinuousLinearMap
  (ContinuousLinearMap.id ℝ ℝ).prodMap (o.prodMap o)

theorem frame_deriv (z : Domain) : HasFDerivAt (frame c) (linear c) z := by
  have e : ⇑(frame c) = fun x => linear c x - (0,c.O c.origin,0) := by
    ext x
    all_goals simp [frame_eq,position_eq,linear]
  rw [e]
  exact (linear c).hasFDerivAt.sub_const _

theorem frame_smooth : ContDiff ℝ ∞ (frame c) := by
  change ContDiff ℝ ∞ (fun z : Domain => (z.1,c.O (z.2.1-c.origin),c.O z.2.2))
  fun_prop

def pull (φ : Weight) : Weight := fun i => φ i ∘ frame c

theorem annular (h : Wedge.Remove.Annular (ψ:=ψ) R ρ φ) (p : 0 < ρ) (k : IsCompact K)
    (top : ∀ t ≥ A, ∀ x, ψ (t,x) = 0)
    (off : ∀ t x, ψ (t,x) ≠ 0 → x ∈ K) :
    Comparison.Local A ((position c) ⁻¹' K) (2*R) (pull c φ) := by
  have j : IsCompact ((position c) ⁻¹' K) := (position c).isCompact_preimage.mpr k
  refine ⟨⟨fun i => ((h.smooth i).comp (frame_smooth c)).of_le (by simp),
    fun i => (h.test.2 i).comp_homeomorph (frame c),fun _ _ i _ => h.nonneg i _,
    fun t ht i y => Classical.byContradiction fun q => (h.support i (frame c (t,y)) q).2.2 (top t ht _)⟩,
    j,fun i _ => h.nonneg i _,?_,ρ,p,?_⟩
  · intro i
    apply closure_minimal _ (isClosed_univ.prod (j.isClosed.prod isClosed_closedBall))
    intro z hz
    obtain ⟨_,u,v⟩ := h.support i (frame c z) hz
    rw [frame_eq,c.O.norm_map] at u
    exact ⟨mem_univ _,off _ _ v,mem_closedBall_zero_iff.mpr u.le⟩
  intro i z hz
  by_contra m
  have g := (h.support i (frame c z) m).1
  rw [frame_eq,c.O.norm_map] at g
  exact hz.not_ge g.le

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rotate
